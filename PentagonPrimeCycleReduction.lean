module
public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Matrix.CharP
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.Tactic.Abel

@[expose] public section

/-!
# Reduction of the prime-cycle Laplacian

The cyclic shift has order dividing the number of vertices. In characteristic
`p` its difference from the identity is nilpotent, which gives the first
coefficient reduction of the Laplacian characteristic polynomial.
-/

namespace PentagonPrimeCycleReduction

private theorem laplacian_eq_factor {R : Type*} [Ring R] {p : ℕ} (hp : 0 < p)
    {S : R} (hS : S ^ p = 1) :
    2 - S - S ^ (p - 1) = (1 - S) * (1 - S ^ (p - 1)) := by
  have hInverse : S * S ^ (p - 1) = 1 := by
    rw [← pow_succ', Nat.sub_add_cancel hp, hS]
  calc
    (2 : R) - S - S ^ (p - 1) =
        (1 - S) * (1 - S ^ (p - 1)) + (1 - S * S ^ (p - 1)) := by
      rw [← one_add_one_eq_two]
      simp only [sub_mul, mul_sub, one_mul, mul_one]
      abel
    _ = _ := by rw [hInverse, sub_self, add_zero]

/-- The Laplacian formed from a shift of order dividing `p` is nilpotent. -/
theorem shiftLaplacian_nilpotent {R : Type*} [Ring R] {p : ℕ} [Fact p.Prime] [CharP R p]
    {S : R} (hS : S ^ p = 1) : IsNilpotent (2 - S - S ^ (p - 1)) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hPower : (1 - S) ^ p = 0 := by
    rw [sub_pow_char_of_commute p (Commute.one_left S), one_pow, hS, sub_self]
  have hShift : Commute S (1 - S ^ (p - 1)) :=
    (Commute.one_right S).sub_right ((Commute.refl S).pow_right _)
  have hFactors : Commute (1 - S) (1 - S ^ (p - 1)) :=
    (Commute.one_left (1 - S ^ (p - 1))).sub_left hShift
  refine ⟨p, ?_⟩
  rw [laplacian_eq_factor hp hS, hFactors.mul_pow, hPower, zero_mul]

/-- The forward translation matrix on the residue classes modulo `p`. -/
noncomputable def shift (p : ℕ) [NeZero p] (R : Type*) [Semiring R] :
    Matrix (ZMod p) (ZMod p) R :=
  Matrix.permMatrixHom (Equiv.addRight (1 : ZMod p))

private theorem translation_pow_apply {p : ℕ} (k : ℕ) (u : ZMod p) :
    (Equiv.addRight (1 : ZMod p) ^ k) u = u + (k : ZMod p) := by
  induction k with
  | zero => simp [Equiv.Perm.one_apply]
  | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih, Nat.cast_succ]
      change u + (k : ZMod p) + 1 = u + ((k : ZMod p) + 1)
      exact add_assoc _ _ _

/-- Advancing `p` steps gives the original vertex. -/
theorem shift_pow {p : ℕ} [NeZero p] (R : Type*) [Semiring R] : shift p R ^ p = 1 := by
  have hPerm : Equiv.addRight (1 : ZMod p) ^ p = 1 := by
    ext u
    rw [translation_pow_apply, ZMod.natCast_self, add_zero, Equiv.Perm.one_apply]
  unfold shift
  rw [← map_pow, hPerm, map_one]

/-- The transpose of the forward shift is the shift backward by one step. -/
theorem shift_transpose (n : ℕ) [NeZero (n + 1)] (R : Type*) [Semiring R] :
    (shift (n + 1) R).transpose = shift (n + 1) R ^ n := by
  let e := Equiv.addRight (1 : ZMod (n + 1))
  have hOrder : e ^ (n + 1) = 1 := by
    ext u
    change (Equiv.addRight (1 : ZMod (n + 1)) ^ (n + 1)) u =
      (1 : Equiv.Perm (ZMod (n + 1))) u
    rw [translation_pow_apply, ZMod.natCast_self, add_zero, Equiv.Perm.one_apply]
  have hInverse : e ^ n = e⁻¹ := eq_inv_of_mul_eq_one_right (by rw [← pow_succ', hOrder])
  change (Matrix.permMatrixHom e : Matrix (ZMod (n + 1)) (ZMod (n + 1)) R).transpose =
    Matrix.permMatrixHom e ^ n
  rw [← map_pow, hInverse]
  simp

/-- The integral cycle Laplacian is symmetric. -/
theorem integralCycle_isSymm (n : ℕ) [NeZero (n + 1)] :
    (2 - shift (n + 1) ℤ - shift (n + 1) ℤ ^ n).IsSymm := by
  have hForward := shift_transpose n ℤ
  have hBackward : (shift (n + 1) ℤ ^ n).transpose = shift (n + 1) ℤ := by
    rw [← hForward, Matrix.transpose_transpose]
  change (2 - shift (n + 1) ℤ - shift (n + 1) ℤ ^ n).transpose = _
  rw [Matrix.transpose_sub, Matrix.transpose_sub, Matrix.transpose_ofNat, hForward, hBackward]
  abel

private theorem trace_shift_power {p k : ℕ} [NeZero p] (hk : 0 < k) (hkp : k < p) :
    (shift p ℤ ^ k).trace = 0 := by
  let e := Equiv.addRight (1 : ZMod p)
  have hEmpty : Function.fixedPoints (⇑((e ^ k)⁻¹)) = ∅ := by
    ext u
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hu
    change ((e ^ k)⁻¹) u = u at hu
    have hForward : (e ^ k) u = u := Equiv.Perm.eq_inv_iff_eq.mp hu.symm
    change (Equiv.addRight (1 : ZMod p) ^ k) u = u at hForward
    rw [translation_pow_apply] at hForward
    have hCast : (k : ZMod p) = 0 := add_left_cancel (hForward.trans (add_zero u).symm)
    have hVal := ZMod.val_natCast_of_lt hkp
    rw [hCast, ZMod.val_zero] at hVal
    omega
  unfold shift
  rw [← map_pow, Matrix.permMatrixHom_apply, Matrix.trace_permutation]
  change ((Function.fixedPoints (⇑((e ^ k)⁻¹))).ncard : ℤ) = 0
  rw [hEmpty, Set.ncard_empty, Nat.cast_zero]

/-- The coefficient below the leading term of the integral cycle polynomial is `-2p`. -/
theorem integralCycle_second_coefficient (p : ℕ) [NeZero p] (hp : 2 < p) :
    (2 - shift p ℤ - shift p ℤ ^ (p - 1)).charpoly.coeff (p - 1) = -2 * (p : ℤ) := by
  have hOne : (shift p ℤ).trace = 0 := by
    simpa only [pow_one] using trace_shift_power (p := p) (k := 1) (by omega) (by omega)
  have hBack : (shift p ℤ ^ (p - 1)).trace = 0 := trace_shift_power (by omega) (by omega)
  have hTraceTwo : (2 : Matrix (ZMod p) (ZMod p) ℤ).trace = (p : ℤ) + (p : ℤ) := by
    rw [← one_add_one_eq_two, Matrix.trace_add, Matrix.trace_one, ZMod.card]
  have hCoeff := Matrix.trace_eq_neg_charpoly_coeff
    (2 - shift p ℤ - shift p ℤ ^ (p - 1))
  rw [ZMod.card, Matrix.trace_sub, Matrix.trace_sub, hOne, hBack, sub_zero, sub_zero,
    hTraceTwo] at hCoeff
  omega

/-- A prime cycle has Laplacian characteristic polynomial `X ^ p` in characteristic `p`. -/
theorem primeCycle_charpoly_mod_prime (p : ℕ) [Fact p.Prime] [NeZero p] :
    (2 - shift p (ZMod p) - shift p (ZMod p) ^ (p - 1)).charpoly = Polynomial.X ^ p := by
  have hNilpotent : IsNilpotent (2 - shift p (ZMod p) - shift p (ZMod p) ^ (p - 1)) :=
    shiftLaplacian_nilpotent (shift_pow (p := p) (ZMod p))
  have hPoly := Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent hNilpotent
  simpa only [ZMod.card] using sub_eq_zero.mp hPoly.eq_zero

/-- Reducing coefficients of the integral cycle polynomial gives `X ^ p`. -/
theorem integralPrimeCycle_charpoly_mod_prime (p : ℕ) [Fact p.Prime] [NeZero p] :
    ((2 - shift p ℤ - shift p ℤ ^ (p - 1)).charpoly.map (Int.castRingHom (ZMod p))) =
      Polynomial.X ^ p := by
  let f := Int.castRingHom (ZMod p)
  have hShift : f.mapMatrix (shift p ℤ) = shift p (ZMod p) := by
    change (shift p ℤ).map f = shift p (ZMod p)
    simp [shift, Equiv.Perm.permMatrix]
  rw [← Matrix.charpoly_map]
  change (f.mapMatrix (2 - shift p ℤ - shift p ℤ ^ (p - 1))).charpoly = Polynomial.X ^ p
  simp only [map_sub, map_ofNat, map_pow, hShift]
  exact primeCycle_charpoly_mod_prime p

end PentagonPrimeCycleReduction
