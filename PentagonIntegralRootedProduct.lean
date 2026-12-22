module
public import PentagonRootedProductMatrix

@[expose] public section

/-! ## Integral form of the rooted-product determinant -/

noncomputable section

open Matrix Polynomial
open Brockian.PentagonRootedProductMatrix

namespace RiemannLab.IntegralRootedProduct

/-- A real spectral decomposition of the outer matrix gives a determinant identity
over the integers, by injectivity of the coefficient map to the reals. -/
theorem charpoly_rooted_product_int {m : Type*} [Fintype m] [DecidableEq m] {n : ℕ}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) (O : Matrix m m ℤ) (hO : O.IsSymm)
    (r : Fin (n + 1)) :
    (rootedProduct A O r).charpoly =
      (A.charpoly • (1 : Matrix m m ℤ[X]) -
        (A.submatrix r.succAbove r.succAbove).charpoly • (C : ℤ →+* ℤ[X]).mapMatrix O).det := by
  let f : ℤ →+* ℝ := Int.castRingHom ℝ
  let g : ℤ[X] →+* ℝ[X] := Polynomial.mapRingHom f
  have hOuter : (O.map f).IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm]
    apply Matrix.IsSymm.ext
    intro i j
    exact congrArg f (hO.apply i j)
  have hRoot : (rootedProduct A O r).map f = rootedProduct (A.map f) (O.map f) r := by
    ext ⟨i,k⟩ ⟨j,l⟩
    by_cases h : k = l <;> simp [rootedProduct, Matrix.single_apply, h]
  have hMinor : (A.submatrix r.succAbove r.succAbove).map f =
      (A.map f).submatrix r.succAbove r.succAbove := rfl
  apply Polynomial.map_injective f (Int.cast_injective (α := ℝ))
  change ((rootedProduct A O r).charpoly).map f =
    g (A.charpoly • (1 : Matrix m m ℤ[X]) -
      (A.submatrix r.succAbove r.succAbove).charpoly • (C : ℤ →+* ℤ[X]).mapMatrix O).det
  rw [← Matrix.charpoly_map, hRoot, charpoly_rootedProduct _ _ hOuter r, RingHom.map_det]
  congr 1
  ext i j
  by_cases h : i = j
  · subst j
    simp [g, ← Matrix.charpoly_map, hMinor, RingHom.mapMatrix_apply, smul_eq_mul]
  · simp [g, ← Matrix.charpoly_map, hMinor, RingHom.mapMatrix_apply, smul_eq_mul, h]

end RiemannLab.IntegralRootedProduct
