"""Exact finite checks for Wheel.characteristic and its multiplicities.

Run with Python 3.9+ and the standard library. Arithmetic predictions use
prime divisors only. Graph checks traverse the actual components. The
smaller matrix checks use neither component ordering nor path spectra.
"""

from collections import Counter
from math import gcd, prod


def prime_divisors(m):
    """Return the distinct primes of the positive integer m."""
    p = 2
    while p * p <= m:
        if m % p == 0:
            yield p
            while m % p == 0:
                m //= p
        p += 1
    if m > 1:
        yield m


def arithmetic(m, primes):
    lifts = m // prod(primes)

    def survivors(offsets):
        return lifts * prod(p - len({s % p for s in offsets}) for p in primes)

    v = survivors((0, 2))
    e = survivors((0, 2, 3, 5))
    t = survivors((0, 2, 3, 5, 6, 8))
    paired = e - 2 * t
    center = v + 2 * t - 2 * e
    counts = (v + t - 2 * e, paired, t)
    mult = (t, paired, center, paired, t)
    if min(counts) < 0 or min(mult) < 0 or sum(mult) != v:
        raise ValueError(("invalid arithmetic prediction", m, counts, mult))
    return counts, mult


def graph(m):
    """Measure paths independently by searching the undirected graph."""
    vertices = {a for a in range(m) if gcd(a, m) == gcd(a + 2, m) == 1}
    remaining = vertices.copy()
    sizes = Counter()
    while remaining:
        stack = [remaining.pop()]
        size = degree_sum = 0
        while stack:
            a = stack.pop()
            size += 1
            for b in ((a - 3) % m, (a + 3) % m):
                if b in vertices:
                    degree_sum += 1
                if b in remaining:
                    remaining.remove(b)
                    stack.append(b)
        if size > 3 or degree_sum != 2 * (size - 1):
            raise ValueError(("unexpected component", m, size, degree_sum))
        sizes[size] += 1
    singles, pairs, triples = counts = sizes[1], sizes[2], sizes[3]
    # Each small path has simple roots, with 2 shared by singles and triples.
    mult = (triples, pairs, singles + triples, pairs, triples)
    if sum(mult) != len(vertices):
        raise ValueError(("vertex count", m, len(vertices), mult))
    return counts, mult


def determinant(rows):
    """Bareiss elimination with row swaps. Consume sparse integer rows."""
    n = len(rows)
    sign = previous = 1
    for k in range(n - 1):
        r = next((i for i in range(k, n) if rows[i].get(k)), None)
        if r is None:
            return 0
        if r != k:
            rows[k], rows[r] = rows[r], rows[k]
            sign = -sign
        top = rows[k]
        pivot = top.pop(k)
        for i in range(k + 1, n):
            row = rows[i]
            factor = row.pop(k, 0)
            # Include fill-in from the pivot row only if its multiplier is nonzero.
            columns = row.keys() | top.keys() if factor else row.keys()
            new = {}
            for j in columns:
                num = pivot * row.get(j, 0) - factor * top.get(j, 0)
                value, rem = divmod(num, previous)
                if rem:
                    raise ArithmeticError(("non-exact Bareiss division", k, i, j))
                if value:
                    new[j] = value
            rows[i] = new
        previous = pivot
    return sign * rows[-1].get(n - 1, 0)


def adjacency(m):
    """Build A from all pairs of retained residues in their numerical order."""
    vertices = [a for a in range(m) if gcd(a * (a + 2), m) == 1]
    return [{j: 1 for j, b in enumerate(vertices) if (a - b) % m in (3, m - 3)}
            for a in vertices]


def charpoly_at(adj, x):
    # xI - H = (x-2)I + A, including at isolated vertices.
    return determinant([row | {i: x - 2} for i, row in enumerate(adj)])


def check_polynomial(m, radical, mult):
    adj = adjacency(m)
    base = adjacency(radical) if radical != m else None
    n = len(adj)
    t, paired, center, other_pair, other_end = mult
    if n != sum(mult) or paired != other_pair or t != other_end:
        raise ValueError(("polynomial degree or symmetry", m, n, mult))
    if base is not None and len(base) * (m // radical) != n:
        raise ValueError(("radical degree", m, radical))
    # Both sides have degree n. Agreement at n+1 distinct integers is exact.
    for x in range(2 - n // 2, 2 - n // 2 + n + 1):
        observed = charpoly_at(adj, x)
        expected = ((x - 2) ** center * ((x - 1) * (x - 3)) ** paired
                    * (x * x - 4 * x + 2) ** t)
        if observed != expected:
            raise ValueError(("characteristic polynomial", m, x, observed, expected))
        if base is not None and observed != charpoly_at(base, x) ** (m // radical):
            raise ValueError(("radical polynomial", m, radical, x))
    return n + 1


def main():
    print("Path counts are ordered by size 1, 2, 3.")
    print("Multiplicities are ordered by 2-sqrt(2), 1, 2, 3, 2+sqrt(2).")
    measured = {}
    histogram = Counter()
    repeated = matrix_cases = matrix_repeated = points = 0
    for m in range(15, 15001, 15):
        primes = tuple(prime_divisors(m))
        radical = prod(primes)
        lifts = m // radical
        counts, mult = arithmetic(m, primes)
        measured[m] = graph(m)
        if measured[m] != (counts, mult):
            raise ValueError(("component comparison", m, measured[m], counts, mult))
        # The radical is an earlier multiple of 15 or m itself.
        scaled = tuple(tuple(lifts * k for k in part) for part in measured[radical])
        if measured[m] != scaled:
            raise ValueError(("radical scaling", m, radical, measured[m], scaled))
        repeated += lifts > 1
        distinct = sum(k > 0 for k in mult)
        expected = 1 if m % 2 == 0 else 3 if radical == 15 else 5
        if distinct != expected:
            raise ValueError(("distinct roots", m, distinct, expected))
        histogram[distinct] += 1
        if m <= 300 or m in (315, 735):
            points += check_polynomial(m, radical, mult)
            matrix_cases += 1
            matrix_repeated += lifts > 1
        if m in (15, 30, 45, 105, 315, 735, 1155):
            print(f"M={m}  rad={radical}  lifts={lifts}  vertices={sum(mult)}"
                  f"  paths={counts}  multiplicities={mult}")

    print(f"Graph, multiplicity and radical scaling checks passed for {len(measured)}"
          f" positive multiples of 15 through 15000 ({repeated} with repeated prime factors).")
    print("Distinct eigenvalues and frequencies:", sorted(histogram.items()))
    print(f"Exact characteristic polynomials passed for {matrix_cases} moduli"
          " (every positive multiple of 15 through 300, plus 315 and 735).")
    print(f"Compared the predicted polynomial at {points} integer samples, degree + 1 per modulus.")
    print(f"Direct radical polynomial checks also passed in the {matrix_repeated}"
          " matrix cases with repeated prime factors.")


if __name__ == "__main__":
    main()
