"""Check the area certificate release with Python integer arithmetic.

From this directory, run:
    c++ -std=c++17 -O3 height.cpp -o height
    ./height > height.csv
    python3 audit_height.py
Optional extra argument: path to counts.csv from the full counting benchmark.
"""
import csv
import sys
from pathlib import Path
from math import gcd, isqrt
from io import StringIO
import subprocess

N = D = 1_000_000


def check(ok, msg):
    if not ok:
        raise ArithmeticError(msg)


def get_rows(stream):
    r = csv.reader(stream)
    check(next(r) == ['s', 'a', 'b', 'c', 'd'], 'CSV header')
    for values in r:
        s, a, b, c, d = map(int, values)
        check(1 <= s <= N and 1 <= d <= D, values)
        check(0 < a < b < c and gcd(a, b) == 1, values)
        check(a*a + b*b == c*c and a*b == 2*s*d*d, values)
        yield (s, a, b, c, d)


def enumerate_primitive(max_area, max_d):
    data = subprocess.run([str(Path('height').resolve()), str(max_area), str(max_d), '--all'],
                          text=True, check=True, capture_output=True)
    return list(get_rows(StringIO(data.stdout)))


def independent(max_area, max_d):
    """Exhaust the bounded certificates by testing divisors of twice the scaled area.

    This uses no primitive Pythagorean parametrization or search bounds on u,v.
    """
    for s in range(1, max_area+1):
        if any(s % (j*j) == 0 for j in range(2, isqrt(s)+1)):
            continue
        for d in range(1, max_d+1):
            product = 2*s*d*d
            for a in range(1, isqrt(product)+1):
                b, r = divmod(product, a)
                if r or gcd(a, b) != 1:
                    continue
                c = isqrt(a*a + b*b)
                if c*c == a*a + b*b:
                    yield (s, a, b, c, d)


def main():
    for max_area, max_d in [(1,1), (500,30), (100,100)]:
        check(sorted(enumerate_primitive(max_area, max_d)) ==
              sorted(independent(max_area, max_d)), ('independent comparison', max_area, max_d))
        print('Independent full divisor search matched at', max_area, max_d)
    squarefree = bytearray([1]) * (N+1)
    for i in range(2, isqrt(N)+1):
        squarefree[i*i::i*i] = bytes(N//(i*i))
    all_rows = enumerate_primitive(N,D)
    check(len(all_rows) == len(set(all_rows)) == 20428, 'primitive row count')
    mins = {}
    for s, a, b, c, d in all_rows:
        check(squarefree[s], s)
        mins[s] = min(mins.get(s,d), d)
    with open('height.csv') as f:
        rows = list(get_rows(f))
    check([r[0] for r in rows] == sorted(mins), 'distinct areas')
    check(len(rows) == 17187, 'expected area count')
    check(set(rows) <= set(all_rows), 'each selected row appears in the full search')
    check(all(mins[s] == d for s, a, b, c, d in rows), 'minima')
    print('Checked all primitive rows:', len(all_rows))
    print('Distinct squarefree areas:', len(rows))
    print('Area coverage after square scaling:', sum(isqrt(N//s) for s in mins))
    print('Minimum common denominator distribution (cumulative)')
    for k in (1,10,100,1000,10000,100000,1000000):
        print(k, sum(d <= k for d in mins.values()))
    if len(sys.argv) > 1:
        with open(sys.argv[1]) as f:
            cases = {int(r['s']):r['balance'] for r in csv.DictReader(f) if int(r['s']) in mins}
        check(set(cases) == set(mins), 'missing areas in count table')
        check(set(cases.values()) == {'positive','zero'}, 'mismatch with count table')
        print('Matched the full count table. Nonzero matches:', sum(v=='positive' for v in cases.values()))


if __name__ == '__main__':
    main()
