module
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.Permutation

@[expose] public section

/-!
# Modular spectral recovery for rooted products with odd prime cycles

Let $p=n+1$ be an odd prime. The outer graph is the cycle on the residue
classes modulo $p$. The rooted product attaches an identical copy of an
integer matrix at every cycle vertex, with the marked coordinate coupled
along the cycle. When the inner matrices are graph Laplacians, this is the
usual Laplacian construction for the rooted product.

If the product characteristic polynomials are congruent coefficientwise
modulo $p^2$, then both attachment characteristic polynomials and both root
principal-minor characteristic polynomials are congruent modulo $p$.
The principal minor keeps the other diagonal entries of the original matrix.
The statement allows arbitrary finite nonempty integer attachment matrices,
possibly of different sizes.

For $p=5$, copies of the three-vertex path rooted at an endpoint and at
the middle give equal first digits and different second digits. This is
a sharpness witness for recovering the information at the root.
-/

noncomputable section

open Matrix Polynomial
open scoped Kronecker

namespace PrimeCycleRecovery

/-- The Laplacian of the cycle on $n+1$ residues. The forward translation
matrix $T$ sends a residue to its successor. The backward translation is
$T^n$, so the cycle Laplacian is $2I-T-T^n$. -/
def cycleLaplacian (n : ℕ) [NeZero (n + 1)] :
    Matrix (ZMod (n + 1)) (ZMod (n + 1)) ℤ :=
  let T : Matrix (ZMod (n + 1)) (ZMod (n + 1)) ℤ :=
    Matrix.permMatrixHom (Equiv.addRight (1 : ZMod (n + 1)))
  2 - T - T ^ n

/-- The rooted product has matrix $A \otimes I+E_{rr}\otimes L$, with the
attachment index first. Only the marked coordinate $r$ is coupled along
the outer cycle. -/
def rootedProduct {v w : ℕ} [NeZero (w + 1)]
    (A : Matrix (Fin (v + 1)) (Fin (v + 1)) ℤ) (r : Fin (v + 1)) :
    Matrix (Fin (v + 1) × ZMod (w + 1)) (Fin (v + 1) × ZMod (w + 1)) ℤ :=
  A ⊗ₖ 1 + Matrix.single r r 1 ⊗ₖ cycleLaplacian w

/-- Delete the row and column at the marked coordinate, leaving all other
matrix entries, including the diagonal, unchanged. -/
def rootMinor {v : ℕ} (A : Matrix (Fin (v + 1)) (Fin (v + 1)) ℤ)
    (r : Fin (v + 1)) : Matrix (Fin v) (Fin v) ℤ :=
  A.submatrix r.succAbove r.succAbove

/-- Reduce each coefficient of an integer polynomial modulo $m$. -/
def reduce (m : ℕ) (f : ℤ[X]) : (ZMod m)[X] :=
  f.map (Int.castRingHom (ZMod m))

/-- Equality of the product polynomials modulo the square of an odd
prime determines the attachment and root-minor polynomials modulo the prime. -/
theorem oddPrime_rootedProduct_modSquare_injective {n a b : ℕ}
    [Fact (n + 1).Prime] [NeZero (n + 1)] (hOdd : 2 < n + 1)
    (A : Matrix (Fin (a + 1)) (Fin (a + 1)) ℤ) (r : Fin (a + 1))
    (B : Matrix (Fin (b + 1)) (Fin (b + 1)) ℤ) (s : Fin (b + 1))
    (h : reduce ((n + 1)^2) (rootedProduct (w := n) A r).charpoly =
      reduce ((n + 1)^2) (rootedProduct (w := n) B s).charpoly) :
    reduce (n + 1) A.charpoly = reduce (n + 1) B.charpoly ∧
      reduce (n + 1) (rootMinor A r).charpoly = reduce (n + 1) (rootMinor B s).charpoly := by
  sorry

/-- The unweighted three-vertex path with the vertices ordered along the path. -/
def threeVertexPath : Matrix (Fin 3) (Fin 3) ℤ :=
  !![1, -1, 0; -1, 2, -1; 0, -1, 1]

/-- Rooting the path at vertex 0 or vertex 1 gives product polynomials
that agree modulo 5 and disagree modulo 25. The cycle has five vertices. -/
theorem path_root_changes_second_digit :
    reduce 5 (rootedProduct (w := 4) threeVertexPath 0).charpoly =
      reduce 5 (rootedProduct (w := 4) threeVertexPath 1).charpoly ∧
    reduce 25 (rootedProduct (w := 4) threeVertexPath 0).charpoly ≠
      reduce 25 (rootedProduct (w := 4) threeVertexPath 1).charpoly := by
  sorry

end PrimeCycleRecovery
