#!/usr/bin/env python3
"""Check two golden-ratio eigenvalues for a finite family of residue graphs.

Run with Python 3.9+ using 'python3 check_golden_paths.py [prime_limit]'.
This is a finite computation, not a Lean proof. No external packages required.
"""
import argparse
from collections import Counter
from math import gcd, isqrt


def path_sizes(m):
    """Walk every surviving component in the +3 direction, including wraps."""
    vertices = {a for a in range(m) if gcd(a, m) == gcd(a + 2, m) == 1}
    starts = [a for a in vertices if (a - 3) % m not in vertices]
    sizes = []
    for a in starts:
        k = 0
        while a in vertices:
            vertices.remove(a)
            k += 1
            a = (a + 3) % m
        sizes.append(k)
    if vertices:
        raise ValueError(f"Non-path component at M={m}")
    return sorted(sizes)


def has_golden_root(k, u, v):
    """Test if x²−ux+v divides det(xI−H) for a k-vertex path H=2I−A.

    The characteristic polynomials obey P_k=(x−2)P_(k−1)−P_(k−2).
    Reduce modulo x²−ux+v. Represent the remainder as ax+b.
    Multiplying by x−2 gives ((u−2)a+b)x−va−2b.
    Start from P_(-1)=0 and P_0=1.
    """
    c, d, a, b = 0, 0, 0, 1
    for _ in range(k):
        c, d, a, b = a, b, (u-2)*a + b - c, -v*a - 2*b - d
    return (a, b) == (0, 0)


def root_counts(sizes):
    """Count paths carrying each value via its irreducible polynomial.

    The first positive eigenvalue of the pentagon Laplacian is
    3−φ = 2−2cos(2π/5). Its minimal polynomial is x²−5x+5.
    The companion value 2−φ = 2−2cos(π/5) has polynomial x²−3x+1.
    """
    return tuple(sum(has_golden_root(k, u, v) for k in sizes)
                 for u, v in [(5, 5), (3, 1)])


def check(limit):
    for m, expected in [(39, [4, 7]), (195, [1]*4 + [2]*4 + [3]*7)]:
        sizes = path_sizes(m)
        hits = root_counts(sizes)
        if sizes != expected or hits != (int(m == 39),)*2:
            raise AssertionError((m, sizes, hits))
        print(f"M={m}  paths by size={dict(Counter(sizes))}  hits (3−φ, 2−φ)={hits}")

    tested, found = 0, 0
    for p in range(7, limit + 1, 2):
        if any(p % d == 0 for d in range(3, isqrt(p) + 1, 2)):
            continue
        # The two excluded positions modulo p are 0 and −2.
        # Their separation j in units of the step solves 3j ≡ −2 mod p.
        j = (-2 * pow(3, -1, p)) % p
        predicted = sorted([j - 1, p - j - 1])
        actual = path_sizes(3*p)
        hits = root_counts(actual)
        if actual != predicted or hits != (int(p % 15 in (1, 2, 13, 14)),)*2:
            raise AssertionError((p, actual, predicted, hits))
        tested += 1
        found += hits[0]
    print(f"5 < p <= {limit}  primes={tested}  with both 3−φ and 2−φ={found}  "
          f"with neither={tested - found}  mismatches=0")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("prime_limit", nargs="?", type=int, default=10_000)
    args = parser.parse_args()
    if args.prime_limit < 7:
        parser.error("prime_limit must be at least 7")
    check(args.prime_limit)
