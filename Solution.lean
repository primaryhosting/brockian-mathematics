module
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Algebra.Polynomial.RingDivision
import PentagonGeneralRootedRecovery

/-!
# Exact spectral recovery for pentagon rooted products

Attach a copy of a real symmetric matrix at each vertex of a five-cycle
and couple only the marked coordinates. The product characteristic
polynomial determines the attachment characteristic polynomial and the
characteristic polynomial of the principal submatrix formed by removing
the marked coordinate. Both statements apply to finite graph Laplacians.
-/

@[expose] public section

noncomputable section

open Matrix Polynomial
open scoped Kronecker

namespace RiemannLab.PentagonExact

/-- The combinatorial Laplacian of the unweighted cycle of length five. -/
def pentagonLaplacian : Matrix (Fin 5) (Fin 5) ℝ :=
  !![2, -1, 0, 0, -1;
     -1, 2, -1, 0, 0;
     0, -1, 2, -1, 0;
     0, 0, -1, 2, -1;
     -1, 0, 0, -1, 2]

/-- The rooted-product matrix for five copies of the attachment, with cycle
edges coupling successive copies at the marked coordinate. The attachment
coordinate occurs first in each product index. -/
def pentagonProduct {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (r : Fin (n + 1)) : Matrix (Fin (n + 1) × Fin 5) (Fin (n + 1) × Fin 5) ℝ :=
  A ⊗ₖ (1 : Matrix (Fin 5) (Fin 5) ℝ) + Matrix.single r r 1 ⊗ₖ pentagonLaplacian

/-- The principal matrix minor deletes the marked row and column. In the
Laplacian case, the degrees on the remaining diagonal are those in the
original attachment. -/
def principalMinor {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (r : Fin (n + 1)) : Matrix (Fin n) (Fin n) ℝ :=
  A.submatrix r.succAbove r.succAbove

/-- At any real point, the multiplicity in the attachment polynomial is
obtained from the product multiplicity by the displayed quotient and
remainder formula. The attachment may have repeated eigenvalues. -/
theorem attachment_root_multiplicity {n : ℕ}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (r : Fin (n + 1))
    (hs : A.IsSymm) (x : ℝ) :
    let k := (pentagonProduct A r).charpoly.rootMultiplicity x
    k / 5 + k % 5 % 2 = A.charpoly.rootMultiplicity x := by
  simpa only [pentagonProduct, pentagonLaplacian,
    Brockian.PentagonRootedProductMatrix.rootedProduct,
    Brockian.PentagonRootedProductMatrix.pentagonLaplacian,
    Brockian.PentagonRootedProductMatrix.pentagonCyclic] using
    Brockian.PentagonGeneralMultiplicities.recover_unshifted_multiplicity A hs r x

/-- Equal rooted-product characteristic polynomials determine both attachment
characteristic polynomials and both marked principal-minor characteristic
polynomials. Each attachment is real symmetric, with no assumption on its
marked coordinate or multiplicities. -/
theorem rooted_polynomials_determine {m n : ℕ}
    (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (r : Fin (m + 1))
    (B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (s : Fin (n + 1))
    (hsA : A.IsSymm) (hsB : B.IsSymm)
    (h : (pentagonProduct A r).charpoly = (pentagonProduct B s).charpoly) :
    A.charpoly = B.charpoly ∧
      (principalMinor A r).charpoly = (principalMinor B s).charpoly := by
  have h' :
      (Brockian.PentagonRootedProductMatrix.rootedProduct A
        Brockian.PentagonRootedProductMatrix.pentagonLaplacian r).charpoly =
      (Brockian.PentagonRootedProductMatrix.rootedProduct B
        Brockian.PentagonRootedProductMatrix.pentagonLaplacian s).charpoly := by
    simpa only [pentagonProduct, pentagonLaplacian,
      Brockian.PentagonRootedProductMatrix.rootedProduct,
      Brockian.PentagonRootedProductMatrix.pentagonLaplacian,
      Brockian.PentagonRootedProductMatrix.pentagonCyclic] using h
  exact RiemannLab.PentagonGeneralRootedRecovery.exact_rooted_polynomials A r B s hsA hsB h'

end RiemannLab.PentagonExact

#print axioms RiemannLab.PentagonExact.attachment_root_multiplicity
#print axioms RiemannLab.PentagonExact.rooted_polynomials_determine
