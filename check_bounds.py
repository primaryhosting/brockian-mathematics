#!/usr/bin/env python3
"""Study 06. Verify two comparison examples with exact arithmetic.

The first example takes the printed coefficients in De Luca, Silverstein and
Torroba, arXiv:2612.30255v1, Section 5.1.2, equation (5.25), as inputs.
It checks the displacement and energy bounds in (5.27) and (5.29). The
physical estimates producing those inputs remain assumptions.

The second example is a separate pair of coupled unit pentagons. Only the
standard library is required. Failed checks raise even under python -O.
"""

from fractions import Fraction as F
from itertools import product


def check(ok, message):
    if not ok:
        raise ArithmeticError(message)


def det(a, b, c):
    """Determinant of the symmetric matrix with rows (a,-b) and (-b,c)."""
    return a*c - b*b


def paper():
    a, b, c = map(F, ("0.979", "0.052", "0.315"))
    j1, j2 = map(F, ("4.10e-7", "2.36e-5"))
    d = det(a, b, c)
    check(a > 0 and d > 0, "positive definiteness")
    lo, hi = F("0.310952"), F("0.310953")
    # M - lo I is positive definite. M - hi I has eigenvalues of opposite signs.
    check(a > lo and det(a-lo, b, c-lo) > 0, "spectral lower bound")
    check(det(a-hi, b, c-hi) < 0, "spectral upper bound")

    # M^{-1} is entrywise nonnegative. Hence M r <= j implies r <= M^{-1} j.
    check(min(a, b, c) >= 0, "inverse entries")
    u, v = (c*j1 + b*j2)/d, (b*j1 + a*j2)/d
    check(a*u - b*v == j1 and c*v - b*u == j2, "inverse action")
    check(0 < u < F("4.44e-6") and 0 < v < F("7.57e-5"), "displacement bounds")
    energy = (j1*u + j2*v)/2
    check(energy < F("8.94e-10"), "energy bound")
    print("Equation (5.25) comparison matrix")
    print(f"det M = {d}")
    print("0.310952 < least eigenvalue < 0.310953")
    print(f"(M^-1 j)_1 = {u} < 4.44e-6")
    print(f"(M^-1 j)_2 = {v} < 7.57e-5")
    print(f"(j^T M^-1 j)/2 = {energy} < 8.94e-10")
    return a, b, c, j1, j2


def robustness(a, b, c, j1, j2):
    # Study 06 extension. The three entries of a symmetric matrix may vary
    # independently by at most delta. The floor is an inclusive lower bound.
    s = F("0.31")
    A, C = a-s, c-s
    # At the adverse corner det(A-d, b+d, C-d) = det(A,b,C) - d*(A+C+2b).
    radius = det(A, b, C)/(A+C+2*b)
    check(F("0.000823907") < radius < F("0.000823908"), "radius bracket")
    check(radius == F(641, 778000), "critical radius")
    check(det(A-radius, b+radius, C-radius) == 0, "boundary determinant")

    # The PSD cone is convex. Its inclusion of the eight corners gives the
    # whole box. Only the adverse corner should lose strict definiteness.
    singular = []
    for i, j, k in product((-1, 1), repeat=3):
        p, q, r = A + i*radius, b + j*radius, C + k*radius
        check(p > 0 and r > 0 and det(p, q, r) >= 0, "corner test")
        if det(p, q, r) == 0:
            singular.append((i, j, k))
    check(singular == [(-1, 1, -1)], "extremal corner")
    # At any larger radius radius+h, h>0, this same vector has shifted
    # quadratic form -h*(x+y)^2, strictly negative.
    x, y = b+radius, A-radius
    check((A-radius)*x == (b+radius)*y and (C-radius)*y == (b+radius)*x,
          "null vector at the boundary")
    check((x+y)**2 > 0, "strict failure beyond boundary")
    print("Independent symmetric entry perturbations at floor 0.31")
    print(f"Maximum radius = {radius}. All eight corners pass, one is singular.")

    # Keep both j components fixed. At the adverse corner the three tested
    # quantities have the form (n + m*d)/(D - K*d). The difference between
    # the target and this fraction changes sign at (target*D - n)/(target*K + m).
    # The denominator stays positive throughout the spectral box.
    D, K = det(a, b, c), a + c + 2*b
    check(D-K*radius > 0 and b-radius > 0, "positive comparison inverses")
    n1, n2 = c*j1+b*j2, b*j1+a*j2
    targets = [
        ("r1", n1, j2-j1, F("4.44e-6"), F(21841, 734928000)),
        ("r2", n2, j1-j2, F("7.57e-5"), F(7543, 43494000)),
        ("energy", (j1*n1 + j2*n2)/2, -(j1-j2)**2/2, F("8.94e-10"), F(31271, 261579720)),
    ]
    limits = {}
    print("Strict bounds with the force vector fixed")
    for idx, (label, n, m, cap, expected) in enumerate(targets):
        check(cap*K + m > 0, "comparison slope")
        d = (cap*D - n)/(cap*K + m)
        check(0 < d < radius and d == expected, label + " threshold")
        check(n + m*d == cap*(D-K*d), label + " boundary")
        # In the positive-definite box the inverse has nonnegative entries.
        # The adverse matrix is no larger entrywise than any other matrix
        # there, so its inverse times j dominates all other responses.
        # Independently check all eight direct solves at each threshold.
        values = []
        for i, j, k in product((-1, 1), repeat=3):
            p, q, r = a + i*d, b + j*d, c + k*d
            denom = det(p, q, r)
            check(denom > 0 and min(p, q, r) > 0, "response corner")
            u, v = (r*j1+q*j2)/denom, (q*j1+p*j2)/denom
            values.append((u, v, (j1*u + j2*v)/2)[idx])
        check(max(values) == cap, label + " adverse corner")
        limits[label] = d
        print(f"{label} requires radius < {d}")
    check(min(limits, key=limits.get) == "r1", "limiting threshold")
    print(f"Joint condition is radius < {min(limits.values())}, limited by r1.")


def pentagons():
    # On a unit pentagon let H be the graph Laplacian and P = 2H - 5I.
    # The following identity P^2 = 5I + 4J, with J the all-ones matrix,
    # implies ||P x||^2 = 5 ||x||^2 for every mean-zero x. Cauchy-Schwarz
    # gives x^T H x >= L ||x||^2 with L = (5 - sqrt(5))/2.
    indices = range(5)
    P = [[-1 if i == j else -2 if (i-j) % 5 in (1, 4) else 0
          for j in indices] for i in indices]

    def apply(x):
        return [sum(row[j]*x[j] for j in indices) for row in P]

    for i in indices:
        check(all(P[i][j] == P[j][i] for j in indices), "symmetry")
        check(apply(P[i]) == [4 + 5*(i == j) for j in indices], "pentagon identity")

    # The real vector z = u + sqrt(5)*v has P z = -sqrt(5)*z.
    # Verify each coefficient separately, without approximating sqrt(5).
    u, v = [4, -1, -1, -1, -1], [0, 1, -1, -1, 1]
    check(sum(u) == sum(v) == 0 and u[0] != 0 and v[0] == 0, "nonzero mean-zero mode")
    check(apply(u) == [-5*t for t in v] and apply(v) == [-t for t in u],
          "exact mode")
    # For two separately centered vectors and k = 1/10, subtracting
    # (L-k)(||x||^2 + ||y||^2) from the coupled energy leaves the two
    # nonnegative single-cycle remainders plus k ||x-y||^2.
    # All three vanish for x = y = z.
    k = F(1, 10)
    # Check the full ten-dimensional eigenvector (z,z) directly.
    # An entry (p,q) denotes p+q*sqrt(5).
    for i in range(10):
        left, right = 5*(i//5) + (i-1) % 5, 5*(i//5) + (i+1) % 5
        def row(w):
            return 2*w[i] - w[left] - w[right] - k*w[(i+5) % 10]
        h = F(5, 2)-k
        check(row(u+u) == h*u[i % 5] - F(5, 2)*v[i % 5], "coupled rational part")
        check(row(v+v) == h*v[i % 5] - F(1, 2)*u[i % 5], "coupled radical part")
    lo, hi = F("1.281966"), F("1.281967")
    check(0 < 5-2*(hi+k) < 5-2*(lo+k), "positive square-root bracket")
    check((5-2*(hi+k))**2 < 5 < (5-2*(lo+k))**2, "pentagon gap bracket")
    print("Two unit pentagons, mean zero on each, cross term -(1/5) x^T y")
    print("1.281966 < sharp lower bound (5 - sqrt(5))/2 - 1/10 < 1.281967")


if __name__ == "__main__":
    robustness(*paper())
    pentagons()
    print("All exact checks passed.")
