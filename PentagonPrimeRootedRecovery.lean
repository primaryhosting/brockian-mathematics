module
public import PentagonIntegralRootedProduct
public import PentagonPrimeDeterminantPencil

@[expose] public section

/-! ## Modulo-prime recovery for the actual odd prime-cycle rooted product -/

noncomputable section

open Matrix Polynomial
open Brockian.PentagonRootedProductMatrix
open PentagonPrimeCycleReduction (shift integralCycle_isSymm)
open PentagonPrimeFullRecovery (reduce encoding cycleCorrection)
open PentagonPrimeDeterminantPencil

namespace RiemannLab.PrimeCycleRootedRecovery

/-- On an odd prime cycle, coefficient data modulo the prime squared for the
actual rooted products determine both attachment polynomials modulo the prime. -/
theorem prime_square_rooted_product_determines_polynomials {n a b : ℕ}
    [Fact (n + 1).Prime] [NeZero (n + 1)] (hOdd : 2 < n + 1)
    (A : Matrix (Fin (a + 1)) (Fin (a + 1)) ℤ) (r : Fin (a + 1))
    (B : Matrix (Fin (b + 1)) (Fin (b + 1)) ℤ) (s : Fin (b + 1))
    (h : reduce ((n + 1)^2)
        (rootedProduct A (2 - shift (n + 1) ℤ - shift (n + 1) ℤ ^ n) r).charpoly =
      reduce ((n + 1)^2)
        (rootedProduct B (2 - shift (n + 1) ℤ - shift (n + 1) ℤ ^ n) s).charpoly) :
    reduce (n + 1) A.charpoly = reduce (n + 1) B.charpoly ∧
      reduce (n + 1) (A.submatrix r.succAbove r.succAbove).charpoly =
        reduce (n + 1) (B.submatrix s.succAbove s.succAbove).charpoly := by
  have hSymm := integralCycle_isSymm n
  rw [RiemannLab.IntegralRootedProduct.charpoly_rooted_product_int A _ hSymm r,
    RiemannLab.IntegralRootedProduct.charpoly_rooted_product_int B _ hSymm s,
    ← encoding_eq_det_pencil n hOdd, ← encoding_eq_det_pencil n hOdd] at h
  apply PentagonPrimeFullRecovery.primeCycle_reduction_injective hOdd _ _ h
  · unfold reduce
    rw [A.charpoly_monic.natDegree_map,
      (A.submatrix r.succAbove r.succAbove).charpoly_monic.natDegree_map]
    simp
  · unfold reduce
    rw [B.charpoly_monic.natDegree_map,
      (B.submatrix s.succAbove s.succAbove).charpoly_monic.natDegree_map]
    simp

end RiemannLab.PrimeCycleRootedRecovery
