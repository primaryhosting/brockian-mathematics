module
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Data.Matrix.Basis
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Tactic

@[expose] public section

/-!
# Pentagon Laplacian and the root-entry determinant formula

The latter formula applies to an arbitrary square matrix. In particular, its
specialization to a characteristic matrix gives each rooted-product block's
factor `P - t Q` directly.
-/

namespace Brockian.PentagonRootedProductMatrix

open Matrix Polynomial
open scoped Kronecker

variable {R : Type*} [CommRing R]

/-- A constant diagonal and constant cyclic neighbor entries on the pentagon. -/
def pentagonCyclic (a b : R) : Matrix (Fin 5) (Fin 5) R :=
  !![a, b, 0, 0, b;
     b, a, b, 0, 0;
     0, b, a, b, 0;
     0, 0, b, a, b;
     b, 0, 0, b, a]

/-- The usual unweighted Laplacian of the cycle of length five. -/
def pentagonLaplacian : Matrix (Fin 5) (Fin 5) R := pentagonCyclic 2 (-1)

/-- A homogeneous version of the pentagon characteristic polynomial. -/
theorem det_pentagonCyclic (a b : R) :
    (pentagonCyclic a b).det = (a + 2 * b) * (a ^ 2 - a * b - b ^ 2) ^ 2 := by
  classical
  simp only [det_succ_row_zero, Fin.sum_univ_succ, Fin.sum_univ_zero, det_fin_zero,
    submatrix_apply, Fin.val_zero, Fin.val_succ]
  simp [pentagonCyclic, Fin.succAbove, Fin.lt_def]
  ring

/-- Scalar multiples of the outer Laplacian produce the quadratic pentagon factor. -/
theorem det_pentagon_pencil (p q : R) :
    (p • (1 : Matrix (Fin 5) (Fin 5) R) - q • (pentagonLaplacian : Matrix (Fin 5) (Fin 5) R)).det =
      p * (p ^ 2 - 5 * p * q + 5 * q ^ 2) ^ 2 := by
  have hmat : p • (1 : Matrix (Fin 5) (Fin 5) R) -
      q • (pentagonLaplacian : Matrix (Fin 5) (Fin 5) R) = pentagonCyclic (p - 2 * q) q := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [pentagonLaplacian, pentagonCyclic, smul_eq_mul] <;> ring
  rw [hmat, det_pentagonCyclic]
  ring

/-- The characteristic polynomial of the pentagon Laplacian, over any commutative ring. -/
theorem charpoly_pentagonLaplacian :
    (pentagonLaplacian : Matrix (Fin 5) (Fin 5) R).charpoly =
      X * (X ^ 2 - 5 * X + 5) ^ 2 := by
  change (pentagonLaplacian : Matrix (Fin 5) (Fin 5) R).charmatrix.det = _
  have hmat : (pentagonLaplacian : Matrix (Fin 5) (Fin 5) R).charmatrix =
      pentagonCyclic ((X : R[X]) - 2) 1 := by
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [pentagonLaplacian, pentagonCyclic, Polynomial.C_ofNat]
  rw [hmat, det_pentagonCyclic]
  ring

/-- The determinant is affine in a single diagonal coordinate, with principal minor as slope. -/
theorem det_add_root_entry {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
    (r : Fin (n + 1)) (t : R) :
    (A + Matrix.single r r t).det = A.det + t * (A.submatrix r.succAbove r.succAbove).det := by
  classical
  have hminor (j : Fin (n + 1)) :
      (A + Matrix.single r r t).submatrix r.succAbove j.succAbove =
        A.submatrix r.succAbove j.succAbove := by
    ext i k
    simp [(Fin.succAbove_ne r i).symm]
  rw [det_succ_row _ r, det_succ_row A r]
  simp_rw [hminor, Matrix.add_apply, mul_add, add_mul]
  rw [Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single r]
  · simp [← two_mul, pow_mul]
  · intro j _ hj
    simp [Ne.symm hj]
  · simp

/-- Removing the root index in the characteristic matrix gives the slope of its rank-one shift. -/
theorem charpoly_add_root_entry {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
    (r : Fin (n + 1)) (t : R) :
    (A + Matrix.single r r t).charpoly = A.charpoly -
      C t * ((A.submatrix r.succAbove r.succAbove).charpoly) := by
  have hupdate : (A + Matrix.single r r t).charmatrix =
      A.charmatrix + Matrix.single r r (-C t) := by
    apply Matrix.ext
    intro i j
    simp only [charmatrix_apply, Matrix.single_apply, Matrix.add_apply, map_add]
    by_cases h : r = i ∧ r = j
    · rw [ite_eq_left h, ite_eq_left h]
      ring
    · rw [ite_eq_right h, ite_eq_right h, map_zero, add_zero, add_zero]
  have hminor : A.charmatrix.submatrix r.succAbove r.succAbove =
      (A.submatrix r.succAbove r.succAbove).charmatrix := by
    ext i j
    simp [charmatrix_apply, Matrix.diagonal_apply, (Fin.succAbove_right_injective).eq_iff]
  change (A + Matrix.single r r t).charmatrix.det = A.charmatrix.det -
    C t * (A.submatrix r.succAbove r.succAbove).charmatrix.det
  rw [hupdate, det_add_root_entry, hminor]
  ring

/-- The Laplacian of a rooted product, indexing the attachment coordinate first. -/
def rootedProduct {m : Type*} [DecidableEq m] {n : ℕ}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (O : Matrix m m R)
    (r : Fin (n + 1)) : Matrix (Fin (n + 1) × m) (Fin (n + 1) × m) R :=
  A ⊗ₖ 1 + Matrix.single r r 1 ⊗ₖ O

private theorem charpoly_blocks {m k : Type*} [DecidableEq m] [DecidableEq k]
    [Fintype m] [Fintype k] (A : k → Matrix m m R) :
    (Matrix.blockDiagonal A).charpoly = ∏ i, (A i).charpoly := by
  have hmat : (Matrix.blockDiagonal A).charmatrix =
      Matrix.blockDiagonal (fun i => (A i).charmatrix) := by
    ext ⟨i, k⟩ ⟨j, l⟩
    by_cases h : k = l
    · subst l
      simp [charmatrix_apply, Matrix.diagonal_apply, Matrix.blockDiagonal_apply]
    · simp [Matrix.blockDiagonal_apply, h]
  simp only [Matrix.charpoly, hmat, Matrix.det_blockDiagonal]

private theorem rootedProduct_diagonal {m : Type*} [DecidableEq m] {n : ℕ}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (d : m → R) (r : Fin (n + 1)) :
    rootedProduct A (Matrix.diagonal d) r =
      Matrix.blockDiagonal (fun i => A + Matrix.single r r (d i)) := by
  ext ⟨i, k⟩ ⟨j, l⟩
  by_cases h : k = l
  · subst l
    simp [rootedProduct, Matrix.blockDiagonal_apply, Matrix.single_apply]
  · simp [rootedProduct, Matrix.blockDiagonal_apply, h]

/-- The rooted-product determinant identity for a real symmetric outer matrix. -/
theorem charpoly_rootedProduct {m : Type*} [Fintype m] [DecidableEq m] {n : ℕ}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (O : Matrix m m ℝ)
    (hO : O.IsHermitian) (r : Fin (n + 1)) :
    (rootedProduct A O r).charpoly =
      (A.charpoly • (1 : Matrix m m ℝ[X]) -
        (A.submatrix r.succAbove r.succAbove).charpoly •
          (C : ℝ →+* ℝ[X]).mapMatrix O).det := by
  classical
  let U : Matrix m m ℝ := hO.eigenvectorUnitary
  let V : Matrix m m ℝ := star U
  let D : Matrix m m ℝ := Matrix.diagonal hO.eigenvalues
  have hVU : V * U = 1 := Unitary.coe_star_mul_self hO.eigenvectorUnitary
  have hUV : U * V = 1 := Unitary.coe_mul_star_self hO.eigenvectorUnitary
  have hdiag : V * O * U = D := by
    simpa [V, U, D, Unitary.conjStarAlgAut_star_apply, Function.comp_def]
      using hO.conjStarAlgAut_star_eigenvectorUnitary
  let IU : Matrix (Fin (n + 1) × m) (Fin (n + 1) × m) ℝ :=
    (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) ⊗ₖ U
  let IV : Matrix (Fin (n + 1) × m) (Fin (n + 1) × m) ℝ :=
    (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) ⊗ₖ V
  have hprod : IV * rootedProduct A O r * IU = rootedProduct A D r := by
    simp only [IV, IU, rootedProduct, Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_kronecker_mul,
      Matrix.one_mul, Matrix.mul_one, hVU, hdiag]
  have hIUV : IU * IV = 1 := by
    simp only [IU, IV, ← Matrix.mul_kronecker_mul, Matrix.mul_one, hUV, Matrix.one_kronecker_one]
  have hchar : (rootedProduct A O r).charpoly = (rootedProduct A D r).charpoly := by
    rw [← hprod, Matrix.charpoly_mul_comm (IV * rootedProduct A O r) IU,
      ← Matrix.mul_assoc, hIUV, Matrix.one_mul]
  let P := A.charpoly
  let Q := (A.submatrix r.succAbove r.succAbove).charpoly
  let Cm : Matrix m m ℝ →+* Matrix m m ℝ[X] := (C : ℝ →+* ℝ[X]).mapMatrix
  have hdiagC : Cm V * Cm O * Cm U = Cm D := by rw [← map_mul, ← map_mul, hdiag]
  have hVUC : Cm V * Cm U = 1 := by rw [← map_mul, hVU, map_one]
  have hpencil :
      Cm V * (P • (1 : Matrix m m ℝ[X]) - Q • Cm O) * Cm U =
        P • (1 : Matrix m m ℝ[X]) - Q • Cm D := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.smul_mul, Matrix.mul_one, hVUC, hdiagC]
  have hdet :
      (P • (1 : Matrix m m ℝ[X]) - Q • Cm O).det =
        (P • (1 : Matrix m m ℝ[X]) - Q • Cm D).det := by
    rw [← hpencil, Matrix.det_mul, Matrix.det_mul, mul_right_comm (Cm V).det,
      ← Matrix.det_mul, hVUC, Matrix.det_one, one_mul]
  have hdiagonal : P • (1 : Matrix m m ℝ[X]) - Q • Cm D =
      Matrix.diagonal (fun i => P - C (hO.eigenvalues i) * Q) := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp [Cm, D, RingHom.mapMatrix_apply, smul_eq_mul, mul_comm]
    · simp [Cm, D, RingHom.mapMatrix_apply, hij]
  change (rootedProduct A O r).charpoly = (P • (1 : Matrix m m ℝ[X]) - Q • Cm O).det
  rw [hchar, hdet, hdiagonal, Matrix.det_diagonal]
  rw [show D = Matrix.diagonal hO.eigenvalues from rfl, rootedProduct_diagonal, charpoly_blocks]
  simp_rw [charpoly_add_root_entry, P, Q]

/-- The characteristic formula for the actual pentagon rooted product. -/
theorem charpoly_rootedPentagon {n : ℕ}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (r : Fin (n + 1)) :
    (rootedProduct A (pentagonLaplacian : Matrix (Fin 5) (Fin 5) ℝ) r).charpoly =
      A.charpoly *
        (A.charpoly ^ 2 - 5 * A.charpoly * (A.submatrix r.succAbove r.succAbove).charpoly +
          5 * (A.submatrix r.succAbove r.succAbove).charpoly ^ 2) ^ 2 := by
  have hO : (pentagonLaplacian : Matrix (Fin 5) (Fin 5) ℝ).IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [pentagonLaplacian, pentagonCyclic]
  have hmap : (C : ℝ →+* ℝ[X]).mapMatrix
      (pentagonLaplacian : Matrix (Fin 5) (Fin 5) ℝ) = pentagonLaplacian := by
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [pentagonLaplacian, pentagonCyclic, RingHom.mapMatrix_apply, Polynomial.C_ofNat]
  rw [charpoly_rootedProduct A _ hO r, hmap, det_pentagon_pencil]

/-- The graph-matrix factorization over the integers, prior to reducing its coefficients. -/
theorem charpoly_rootedPentagon_int {n : ℕ}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) (r : Fin (n + 1)) :
    (rootedProduct A (pentagonLaplacian : Matrix (Fin 5) (Fin 5) ℤ) r).charpoly =
      A.charpoly *
        (A.charpoly ^ 2 - 5 * A.charpoly * (A.submatrix r.succAbove r.succAbove).charpoly +
          5 * (A.submatrix r.succAbove r.succAbove).charpoly ^ 2) ^ 2 := by
  let f : ℤ →+* ℝ := Int.castRingHom ℝ
  have hcycle : (pentagonLaplacian : Matrix (Fin 5) (Fin 5) ℤ).map f =
      (pentagonLaplacian : Matrix (Fin 5) (Fin 5) ℝ) := by
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [f, pentagonLaplacian, pentagonCyclic]
  have hroot :
      (rootedProduct A (pentagonLaplacian : Matrix (Fin 5) (Fin 5) ℤ) r).map f =
        rootedProduct (A.map f) (pentagonLaplacian : Matrix (Fin 5) (Fin 5) ℝ) r := by
    rw [← hcycle]
    ext ⟨i,k⟩ ⟨j,l⟩
    by_cases h : k = l <;> simp [rootedProduct, Matrix.single_apply, h]
  have hminor :
      (A.submatrix r.succAbove r.succAbove).map f =
        (A.map f).submatrix r.succAbove r.succAbove := rfl
  apply Polynomial.map_injective f (Int.cast_injective (α := ℝ))
  simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_add,
    Polynomial.map_ofNat, ← Matrix.charpoly_map, hroot, hminor]
  exact charpoly_rootedPentagon (A.map f) r

#print axioms det_pentagon_pencil
#print axioms charpoly_pentagonLaplacian
#print axioms charpoly_add_root_entry
#print axioms charpoly_rootedPentagon
#print axioms charpoly_rootedPentagon_int

end Brockian.PentagonRootedProductMatrix
