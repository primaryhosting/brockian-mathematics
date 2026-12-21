#!/usr/bin/env python3
"""Certify the example at amplitude 1/1000 with integer arithmetic.

Pairs (a,b) represent a + b sqrt(5). The matrix tested at loss d has
been multiplied by 10^15 to remove all denominators. No eigensolver,
radicals evaluated in floating point or Lean files are needed.
"""

from itertools import permutations


def add(x, y):
    return x[0] + y[0], x[1] + y[1]


def scale(c, x):
    return c * x[0], c * x[1]


def mul(x, y):
    a, b = x
    c, d = y
    return a * c + 5 * b * d, a * d + b * c


def sign(x):
    a, b = x
    if a == 0:
        return (b > 0) - (b < 0)
    if a < 0:
        return -sign((-a, -b))
    # a is positive here. Equality is impossible because sqrt(5) is irrational.
    return 1 if b >= 0 or a*a > 5*b*b else -1


def minor(m, k):
    total = (0, 0)
    for p in permutations(range(k)):
        inversions = sum(p[i] > p[j] for i in range(k) for j in range(i+1, k))
        term = ((-1)**inversions, 0)
        for i, j in enumerate(p):
            term = mul(term, m[i][j])
        total = add(total, term)
    return total


S = 10**15


def signs(order, d):
    # Start with (2/5) 11ᵀ. This sets the constant eigenvalue to 2
    # while leaving the mean-zero restriction of the Laplacian unchanged.
    m = [[(2*S//5, 0) for _ in range(5)] for _ in range(5)]
    a = (S + S//1000, 0)
    b = (S - S//4000, S//4000)
    c = (S - S//4000, -S//4000)
    weights = [a, b, c, c, b]
    for i, idx in enumerate(order):
        w = weights[idx]
        j = (i+1) % 5
        for u, v, s in [(i,i,1), (j,j,1), (i,j,-1), (j,i,-1)]:
            m[u][v] = add(m[u][v], scale(s, w))
        # Subtract S * ((5 - sqrt(5))/2 - d/S) on the diagonal.
        m[i][i] = add(m[i][i], (d - 5*S//2, S//2))
    return [sign(minor(m, k)) for k in range(1, 6)]


def certify(order, lo):
    if sorted(order) != list(range(5)):
        raise ValueError("Expected a permutation")
    # A negative principal minor rules out positive semidefiniteness.
    # All positive leading minors imply positive definiteness by Sylvester.
    # Since the tested threshold is below 2, this traps the mean-zero gap.
    hi = lo + 1
    if -1 not in signs(order, lo) or signs(order, hi) != [1]*5:
        raise ArithmeticError("The proposed interval failed")
    print(f"{order}    {lo}/{S} < loss < {hi}/{S}")
    return lo, hi


if __name__ == "__main__":
    a, b = certify([0,1,2,3,4], 559469474)
    c, d = certify([0,2,4,1,3], 691541849787)
    if not (0 < a and 1236*b < c and d < 1237*a):
        raise ArithmeticError("Ratio check failed")
    print("1236 < reordered loss / original loss < 1237")
