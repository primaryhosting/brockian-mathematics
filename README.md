# Exact spectral recovery for pentagon rooted products

For a real symmetric attachment matrix \(A\) and marked coordinate \(r\), take a copy of \(A\) at each vertex of a five-cycle. Couple adjacent copies at coordinate \(r\) with the ordinary cycle Laplacian. The resulting matrix has the form \(A\otimes I_5+E_{rr}\otimes L(C_5)\). The attachment polynomial is \(P(X)=\det(XI-A)\), and the marked minor polynomial is \(Q(X)=\det(XI-A^{(r)})\), where \(A^{(r)}\) is obtained by deleting row and column \(r\). For an ordinary graph Laplacian, all retained diagonal degrees still come from the original graph.

Let \(k\) be the algebraic multiplicity of a real root in the product characteristic polynomial. Its multiplicity in \(P\) is \(\lfloor k/5\rfloor+((k\bmod 5)\bmod 2)\). Consequently equality of two product characteristic polynomials implies equality of their attachment polynomials. It also implies equality of their marked minor polynomials. The result allows different nonempty attachment orders, repeated eigenvalues and arbitrary marked coordinates.

## Proof outline

The cycle diagonalization splits the product into an unshifted attachment and two pairs of rank-one shifts. For a given eigenvalue, the kernel of evaluation at the marked coordinate is shared by the three distinct shifts. Each shift adds at most one eigenvector direction visible at the mark, and symmetry makes such a direction possible in at most one of the three shifts. The shared multiplicity contributes a multiple of five. The remainder identifies which shift has the additional direction.

The determinant formula yields the product polynomial \(P B^2\), with \(B=P^2-5PQ+5Q^2\). After recovering \(P\), monicity determines \(B\) from its square. The map from \(Q\) to \(B\) is injective among the polynomials of degree below \(\deg(P)\). Equality for \(Q_1\) and \(Q_2\) gives \((Q_1-Q_2)(Q_1+Q_2-P)=0\). The second factor has leading coefficient minus one, so the first factor vanishes.

The checked assertions concern characteristic polynomials and their multiplicities. They apply to the graph Laplacian specialization without any connectivity or simplicity-of-spectrum assumption.

## Statements and proof provenance

[Challenge.lean](Challenge.lean) states both conclusions with the cycle matrix and coupling written out. [Solution.lean](Solution.lean) connects the identical model and statements to the project proofs. [exact-pentagon-recovery.comparator.json](exact-pentagon-recovery.comparator.json) selects the two statements and the three standard Lean axioms. [formalization.yaml](formalization.yaml) records the origin of the statements and the role of Codex.

The forward rooted-product spectral formulas are classical. The proof above uses them for the inverse question of which attachment invariants are determined by the product. Literature priority for this inverse formulation has not been independently established. [Godsil and McKay](https://doi.org/10.1017/S0004972700007760) · [Heydari and Taeri](https://www.sciencedirect.com/science/article/pii/S0024379508002590)

## Reproduce the checks

Use the Lean version pinned in `lean-toolchain`.

```sh
lake exe cache get
lake build
scripts/verify-comparator.sh .
```

The Comparator helper adds the bundled con-ron and NanoDa kernels to a temporary copy of the configuration. It leaves `exact-pentagon-recovery.comparator.json` in Palomar's intake format.
