"""Reproduce small.csv using only Python 3.9+ and integer arithmetic.

The program independently computes the finite parity counts, enumerates
primitive Euclid parameters u <= 5000 and, for the remaining cases, checks
larger integer seeds from Mauro Fiorentini, Numeri congruenti minori di 1000,
https://www.bitman.name/math/table/29 (Euclid parameter columns only).
Each denominator is recomputed from the area and validated exactly.
No optimality of the larger witnesses or general converse is assumed.
"""
import csv
from math import gcd, isqrt
from pathlib import Path

SEEDS = {
    23: (24336, 17689),
    37: (777925, 1764),
    47: (14561856, 2289169),
    53: (1873180325, 1158313156),
    61: (12079525, 10227204),
    62: (39200, 22801),
    79: (169000000, 166952241),
    87: (17956, 169),
    94: (14112, 529),
    101: (44715091781, 3975302500),
    103: (8780605285453456, 7551929273974569),
    118: (716311250, 19298449),
    127: (306317326339867638016, 305111826865145547009),
    133: (256036, 143811),
    134: (2084882, 14161),
    142: (4918336200, 164070481),
    143: (101124, 1849),
    149: (93125, 56644),
    151: (115600, 35721),
    157: (443624018997429899709925, 166136231668185267540804),
    158: (768800, 579121),
    159: (33124, 11449),
    166: (197646962, 96020401),
    167: (115222229136, 3447686089),
    173: (2404644000341688241925, 2367961190733987384484),
    181: (3073858021, 1221502500),
    183: (17853541, 456300),
    191: (404727588018561600, 384957657745092721),
    197: (1991322221917925, 103880003159716),
    199: (13933945152400, 273684876201),
}
CAP = 200


def require(test, info):
    if not test:
        raise ValueError(info)


def count(s, coeff):
    m, b = (s, 2) if s % 2 else (s // 2, 4)
    def box(k):
        r = isqrt(m // k)
        return range(-r, r+1)
    return sum(x*x + b*y*y + coeff*z*z == m
               for x in box(1) for y in box(b) for z in box(coeff))


def squarefree(s):
    return all(s % (j*j) for j in range(2, isqrt(s)+1))


def certificate(s, u, v):
    require(u > v > 0 and gcd(u, v) == 1 and (u-v) % 2, (s, u, v))
    a, b = sorted((u*u-v*v, 2*u*v))
    c = u*u+v*v
    d = isqrt(a*b//(2*s))
    require(d > 0 and a*b == 2*s*d*d and a*a+b*b == c*c, (s, u, v))
    return (a, b, c, d)


def search(limit):
    # Each of u, v, u-v, u+v is coprime to the other three for these
    # parameters. Thus the squarefree parts can be multiplied directly.
    sf = list(range(2*limit+1))
    for i in range(2, isqrt(2*limit)+1):
        for j in range(i*i, len(sf), i*i):
            while sf[j] % (i*i) == 0:
                sf[j] //= i*i
    found = {}
    for u in range(2, limit+1):
        for v in range(1+u%2, u, 2):
            s = sf[u]*sf[v]*sf[u-v]*sf[u+v]
            if s <= CAP and gcd(u, v) == 1:
                w = certificate(s, u, v)
                if s not in found or w[-1] < found[s][-1]:
                    found[s] = w
    return found


def main():
    found = search(5000)
    print("From search",len(found),"from published seeds",len(SEEDS))
    require(not set(found).intersection(SEEDS), "overlap")
    for s,(u,v) in SEEDS.items():
        found[s] = certificate(s, u, v)
    targets = [s for s in range(1, CAP+1) if squarefree(s)]
    balance = {s for s in targets if count(s, 8) == 2*count(s, 32)}
    require(set(found)==balance, set(found)^balance)
    print("Squarefree targets",len(targets),"passing",len(balance))
    with Path(__file__).with_name("small.csv").open('w', newline='') as f:
        out = csv.writer(f, lineterminator="\n")
        out.writerow(["s", "a", "b", "c", "d"])
        for s in sorted(found):
            out.writerow((s, *found[s]))


if __name__ == '__main__':
    main()
