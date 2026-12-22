module
public import PentagonPrimeFullRecovery
public import Mathlib.Algebra.Polynomial.Homogenize

@[expose] public section

/-! # The homogeneous encoding is the determinant pencil -/

open Polynomial PentagonPrimeFullRecovery PentagonPrimeModularRecovery PentagonPrimeCycleReduction
open scoped BigOperators

namespace PentagonPrimeDeterminantPencil

private noncomputable def variablePencil {ι : Type*} [DecidableEq ι] [Fintype ι]
    (A : Matrix ι ι ℤ) : Matrix ι ι (MvPolynomial (Fin 2) ℤ) :=
  (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℤ) •
      (1 : Matrix ι ι (MvPolynomial (Fin 2) ℤ)) -
    (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) ℤ) •
      (MvPolynomial.C : ℤ →+* MvPolynomial (Fin 2) ℤ).mapMatrix A

private theorem homogenize_charpoly {ι : Type*} [DecidableEq ι] [Fintype ι] (A : Matrix ι ι ℤ) :
    A.charpoly.homogenize (Fintype.card ι) = (variablePencil A).det := by
  classical
  have hDegree (i j : ι) : (A.charmatrix i j).natDegree ≤ 1 := by
    by_cases h : i = j
    · subst j
      rw [Matrix.charmatrix_apply_eq, natDegree_X_sub_C]
    · rw [Matrix.charmatrix_apply_ne A i j h]
      simp
  have hEntry (i j : ι) : (A.charmatrix i j).homogenize 1 = variablePencil A i j := by
    by_cases h : i = j
    · subst j
      rw [Matrix.charmatrix_apply_eq, homogenize_sub, homogenize_X (by decide), homogenize_C]
      simp [variablePencil, smul_eq_mul, mul_comm]
    · rw [Matrix.charmatrix_apply_ne A i j h, homogenize_neg, homogenize_C]
      simp [variablePencil, h, smul_eq_mul, mul_comm]
  rw [Matrix.charpoly, Matrix.det_apply', Matrix.det_apply', Polynomial.homogenize_finsetSum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [← Polynomial.C_eq_intCast (↑(Equiv.Perm.sign σ) : ℤ), Polynomial.homogenize_C_mul, map_intCast]
  congr 1
  have hSum : (∑ _ : ι, 1) = Fintype.card ι := by simp
  rw [← hSum, Polynomial.homogenize_finsetProd (fun i _ ↦ hDegree (σ i) i)]
  exact Finset.prod_congr rfl fun i _ ↦ hEntry (σ i) i

set_option maxHeartbeats 600000 in
private theorem evaluate_homogenized_encoding (n : ℕ) (c : ℤ) (a : ℕ → ℤ) (P Q : ℤ[X]) :
    MvPolynomial.aeval ![P, Q] ((encoding n c a X 1).homogenize (n + 1)) =
      encoding n c a P Q := by
  let e : MvPolynomial (Fin 2) ℤ →ₐ[ℤ] ℤ[X] := MvPolynomial.aeval ![P, Q]
  have hEval (m : ℕ) (hm : m ≤ n + 1) :
      e (((X : ℤ[X]) ^ m).homogenize (n + 1)) = P ^ m * Q ^ (n + 1 - m) := by
    rw [Polynomial.homogenize_X_pow hm]
    simp [e]
  have hC (z : ℤ) : e (MvPolynomial.C z) = C z := by simp [e]
  change e _ = _
  simp only [encoding, firstCorrection, one_pow, mul_one, homogenize_add, homogenize_C_mul,
    homogenize_finsetSum, map_add, map_mul, map_sum, hC]
  rw [hEval (n + 1) le_rfl, hEval n (by omega)]
  simp only [Nat.sub_self, pow_zero, mul_one, Nat.add_sub_cancel_left, pow_one, mul_assoc]
  apply congrArg (fun x : ℤ[X] =>
    P ^ (n + 1) + C ((n + 1 : ℕ) : ℤ) * (C c * (P ^ n * Q) + x))
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi' := Finset.mem_range.mp hi
  rw [hEval (n - 1 - i) (by omega)]
  have hExponent : n + 1 - (n - 1 - i) = i + 2 := by omega
  rw [hExponent]

/-- For the actual prime cycle, evaluating the homogeneous encoding gives its determinant pencil. -/
theorem encoding_eq_det_pencil (n : ℕ) [Fact (n + 1).Prime] [NeZero (n + 1)] (hOdd : 2 < n + 1)
    (P Q : ℤ[X]) :
    encoding n (-2) (cycleCorrection n) P Q =
      (P • (1 : Matrix (ZMod (n + 1)) (ZMod (n + 1)) ℤ[X]) -
        Q • (C : ℤ →+* ℤ[X]).mapMatrix (2 - shift (n + 1) ℤ - shift (n + 1) ℤ ^ n)).det := by
  let A : Matrix (ZMod (n + 1)) (ZMod (n + 1)) ℤ :=
    2 - shift (n + 1) ℤ - shift (n + 1) ℤ ^ n
  have hOuter : encoding n (-2) (cycleCorrection n) X 1 = A.charpoly := by
    simpa only [cyclePolynomial, Nat.add_sub_cancel, A] using primeCycle_outer_normal_form n hOdd
  have hHomogeneous : A.charpoly.homogenize (n + 1) = (variablePencil A).det := by
    simpa only [ZMod.card] using homogenize_charpoly A
  rw [← evaluate_homogenized_encoding n (-2) (cycleCorrection n), hOuter, hHomogeneous,
    AlgHom.map_det]
  congr 1
  ext i j
  by_cases h : i = j <;>
    simp [variablePencil, RingHom.mapMatrix_apply, h, smul_eq_mul, A]

/-- The odd prime cycle's determinant pencil modulo `p²` determines both inputs modulo `p`. -/
theorem det_pencil_reduction_injective {n : ℕ} [Fact (n + 1).Prime] [NeZero (n + 1)]
    (hOdd : 2 < n + 1) {P Q R S : ℤ[X]}
    (hQ : (reduce (n + 1) Q).natDegree < (reduce (n + 1) P).natDegree)
    (hS : (reduce (n + 1) S).natDegree < (reduce (n + 1) R).natDegree)
    (hEqual :
      let A : Matrix (ZMod (n + 1)) (ZMod (n + 1)) ℤ[X] :=
        (C : ℤ →+* ℤ[X]).mapMatrix (2 - shift (n + 1) ℤ - shift (n + 1) ℤ ^ n)
      reduce ((n + 1)^2) (P • (1 : Matrix (ZMod (n + 1)) (ZMod (n + 1)) ℤ[X]) - Q • A).det =
      reduce ((n + 1)^2) (R • (1 : Matrix (ZMod (n + 1)) (ZMod (n + 1)) ℤ[X]) - S • A).det) :
    reduce (n + 1) P = reduce (n + 1) R ∧ reduce (n + 1) Q = reduce (n + 1) S := by
  dsimp only at hEqual
  rw [← encoding_eq_det_pencil n hOdd P Q, ← encoding_eq_det_pencil n hOdd R S] at hEqual
  exact primeCycle_reduction_injective hOdd hQ hS hEqual

end PentagonPrimeDeterminantPencil
