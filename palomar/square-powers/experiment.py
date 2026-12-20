"""Deterministic exact checks for SquarePower. Run with Python and SymPy 1.14.0.

The finite examples exercise the indexing and the trace formula. Solution.lean
contains the proofs for general matrices and copy counts.
"""
from itertools import product

import sympy as sp
from sympy import Matrix, Rational, diag, eye, kronecker_product as kron


def check(actual, expected, label):
    if actual != expected:
        raise AssertionError(f"{label}: got {actual}, expected {expected}")


def partial_transpose(k, q):
    """Transpose the second factor. A pair (a,b) has index q*a + b."""
    check(k.shape, (q*q, q*q), "pair dimensions")
    return Matrix(q*q, q*q, lambda i, j: k[q*(i//q) + j%q, q*(j//q) + i%q])


def witness(k, q):
    return partial_transpose(k, q) * partial_transpose(k.inv(), q)


def score(k, q):
    m = witness(k, q)
    return (m*m).trace()


def edge_sum(q):
    pairs = list(product(range(q), repeat=2))
    s = Matrix([[int((a, b) == (d, c)) for c, d in pairs] for a, b in pairs])
    p = Matrix([[int(a == b and c == d) for c, d in pairs] for a, b in pairs])
    check(partial_transpose(s, q), p, "swap to bell")
    check(partial_transpose(p, q), s, "bell to swap")
    w = s + p
    check(w.inv(), s - p/(q+1), "inverse")
    return w


def grouped_square(k):
    """Reorder (a0,b0,a1,b1) to (a0,a1,b0,b1) in rows and columns."""
    order = [8*a0 + 4*b0 + 2*a1 + b1
             for a0, a1, b0, b1 in product(range(2), repeat=4)]
    return kron(k, k).extract(order, order)


def site(start):
    """Dense invertible 4 by 4 matrix acting jointly on both bits of one site."""
    m = Matrix([[(i+start)**j for j in range(4)] for i in range(4)])
    check(m.det(), 12, "Vandermonde determinant")
    # Rearranging row and column bits would give rank one for a tensor product.
    rearranged = Matrix([[m[2*i+j, 2*k+l] for j, l in product(range(2), repeat=2)]
                         for i, k in product(range(2), repeat=2)])
    check(rearranged.rank() > 1, True, "joint action on both bits")
    return m


def main():
    print(f"SymPy {sp.__version__} | exact matrix checks")
    print("score(K) = tr((pt(K) pt(K^-1))^2)")
    for q in (2, 3, 4):
        w = edge_sum(q)
        expected = (q*q + q - 1)**2 + Rational(q*q - 1, (q+1)**2)
        direct = score(w, q)
        check(direct, expected, "edge score")
        diagonal = diag(*range(1, q*q+1))
        check(score(diagonal, q), q*q, "diagonal score")
        print(f"q={q}  score(S+P)={direct}  formula={expected}  diagonal={q*q}")

    w = edge_sum(2)
    x = Matrix([[0, 1], [1, 0]])
    prime = Matrix([[1, 0, 0, 2], [0, 1, 0, 0], [0, 0, 1, 0], [2, 0, 0, 1]])
    check(w*kron(x, x), prime, "binary column flips")
    single = score(prime, 2)
    check(single, Rational(76, 3), "binary score")
    print(f"q=2  W'_2 = (S+P)(X x X)  score={single}")

    a, b, c, d = map(site, (1, 2, 3, 4))
    print("n=2  four dense joint site maps, each invertible and non-product")
    for name, k in (("W_2", w), ("W'_2", prime)):
        g = grouped_square(k)
        y = kron(a, b) * g * kron(c, d)
        z = kron(a, d.T)
        check(witness(y, 4)*z, z*witness(g, 4), "similarity")
        direct, mixed = score(g, 4), score(y, 4)
        check(direct, single**2, "grouped product formula")
        check(mixed, direct, "four-site invariance")
        print(f"{name}  grouped={direct}  mixed={mixed}  predicted={single**2}")
    diag_score = score(diag(*range(1, 17)), 4)
    product_score = score(kron(a, b), 4)
    check((diag_score, product_score), (16, 16), "control scores")
    print(f"n=2  diagonal={diag_score}  invertible product={product_score}")

    # Fix the second pair to 01 on both sides. In W_2 the row 01 selects 10.
    keep = [4*i+j for i in (0, 2) for j in (1, 3)]
    compressed = (grouped_square(w)*kron(c, d)).extract(keep, keep)
    e10 = c.extract([1, 3], [0, 2])
    f01 = d.extract([0, 2], [1, 3])
    check(compressed, w*kron(e10, f01), "01 compression")
    check(score(compressed, 2), single, "compressed score")
    print(f"n=2  01 compression = W_2 (E[.1,.0] x F[.0,.1])  score={single}")

    print("\nBinary operator-norm lower bound (5^n - 4^n)/(5^n + 4^n)")
    print("n     exact                           approximate")
    for n in (1, 2, 5, 10, 20):
        r = Rational(5, 4)**n
        gap = Rational(5**n - 4**n, 5**n + 4**n)
        check(gap, (r-1)/(r+1), "binary gap")
        print(f"{n:<5} {str(gap):<31} {float(gap):.10f}")
    print("All checks passed.")


if __name__ == "__main__":
    main()
