module
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.GCongr

@[expose] public section

/-!
# Reordering the same edge weights on an odd cycle

Vertices are residues modulo n. Weight w i is on the edge from i to i+1.
The gap is specified variationally on the subspace of zero mean.
-/
namespace CycleOrder

noncomputable def theta (n : ℕ) : ℝ := 2 * Real.pi / (n : ℝ)

noncomputable def lam (n : ℕ) : ℝ := 2 - 2 * Real.cos (theta n)

variable {n : ℕ} [NeZero n]

noncomputable def X (i : ZMod n) : ℝ := Real.cos (i.val * theta n)
noncomputable def Y (i : ZMod n) : ℝ := Real.sin (i.val * theta n)

def B (w : ZMod n → ℝ) (g : ℝ) (x y : ZMod n → ℝ) : ℝ :=
  (∑ i, w i * (x i - x (i+1)) * (y i - y (i+1))) - g * ∑ i, x i * y i

/-- The Rayleigh quotient on nonzero mean-zero vectors is at least g. -/
def Lower (w : ZMod n → ℝ) (g : ℝ) : Prop :=
  ∀ x : ZMod n → ℝ, (∑ i, x i) = 0 → 0 ≤ B w g x x

private theorem rotate_eval (i : ZMod n) (f : ℝ → ℝ)
    (hf : ∀ x, f (x + 2 * Real.pi) = f x) :
    f (((i+1).val : ℝ) * theta n) = f ((i.val : ℝ) * theta n + theta n) := by
  have hi := ZMod.val_lt i
  rw [ZMod.val_add, ZMod.val_one_eq_one_mod, Nat.add_mod_mod]
  by_cases h : i.val + 1 < n
  · rw [Nat.mod_eq_of_lt h, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
  have he : i.val + 1 = n := by omega
  have hm : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have ht : (i.val : ℝ) * theta n + theta n = 2 * Real.pi := by
    calc
      _ = ((i.val + 1 : ℕ) : ℝ) * theta n := by push_cast; ring
      _ = 2 * Real.pi := by rw [he]; unfold theta; field_simp
  rw [he, Nat.mod_self, Nat.cast_zero, zero_mul, ht]
  simpa only [zero_add] using (hf 0).symm

omit [NeZero n] in
private theorem cos_bounds (hn : 3 ≤ n) : -1 < Real.cos (theta n) ∧ Real.cos (theta n) < 1 := by
  have hn' : 2 < (n : ℝ) := by exact_mod_cast (show 2 < n by omega)
  have hn₀ : 0 < (n : ℝ) := by linarith
  have hp : 0 < theta n := by unfold theta; positivity
  have hl : theta n < Real.pi := by
    apply (div_lt_iff₀ hn₀).mpr
    nlinarith [mul_lt_mul_of_pos_left hn' Real.pi_pos]
  have h₁ := Real.cos_lt_cos_of_nonneg_of_le_pi hp.le le_rfl hl
  have h₂ := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hl.le hp
  simpa only [Real.cos_pi, Real.cos_zero] using And.intro h₁ h₂

omit [NeZero n] in
theorem lam_bounds (hn : 3 ≤ n) : 0 < lam n ∧ lam n < 4 := by
  obtain ⟨hl, hu⟩ := cos_bounds hn
  unfold lam
  constructor <;> linarith

omit [NeZero n] in
theorem XY_unit (i : ZMod n) : X i ^ 2 + Y i ^ 2 = 1 := by
  unfold X Y
  rw [add_comm, Real.sin_sq_add_cos_sq]

theorem trig_shift (i : ZMod n) :
    X (i+1) = X i * Real.cos (theta n) - Y i * Real.sin (theta n) ∧
    Y (i+1) = Y i * Real.cos (theta n) + X i * Real.sin (theta n) := by
  unfold X Y
  rw [rotate_eval i Real.cos Real.cos_add_two_pi, rotate_eval i Real.sin Real.sin_add_two_pi,
    Real.cos_add, Real.sin_add]
  exact ⟨rfl, rfl⟩

theorem trig_prev (i : ZMod n) :
    X (i-1) = X i * Real.cos (theta n) + Y i * Real.sin (theta n) ∧
    Y (i-1) = Y i * Real.cos (theta n) - X i * Real.sin (theta n) := by
  obtain ⟨hx, hy⟩ := trig_shift (i - 1)
  rw [sub_add_cancel] at hx hy
  have hu := Real.sin_sq_add_cos_sq (theta n)
  constructor
  · linear_combination -(Real.cos (theta n)) * hx - Real.sin (theta n) * hy - X (i-1) * hu
  · linear_combination Real.sin (theta n) * hx - Real.cos (theta n) * hy - Y (i-1) * hu

/-- The sums of the two coordinates are invariant under rotation by the
first angle. The only invariant vector is zero. -/
theorem trig_zero (hn : 3 ≤ n) :
    (∑ i : ZMod n, X i) = 0 ∧ (∑ i : ZMod n, Y i) = 0 := by
  have hr (f : ZMod n → ℝ) : (∑ i, f i) = ∑ i, f (i + 1) :=
    (Equiv.sum_comp (Equiv.addRight (1 : ZMod n)) f).symm
  have hx := hr X
  have hy := hr Y
  simp only [fun i : ZMod n => (trig_shift i).1, Finset.sum_sub_distrib, ← Finset.sum_mul] at hx
  simp only [fun i : ZMod n => (trig_shift i).2, Finset.sum_add_distrib, ← Finset.sum_mul] at hy
  have hp := (lam_bounds hn).1
  unfold lam at hp
  have hu := Real.sin_sq_add_cos_sq (theta n)
  constructor
  · refine (mul_eq_zero.mp (show (2 - 2 * Real.cos (theta n)) *
      (∑ i : ZMod n, X i) = 0 from ?_)).resolve_left hp.ne'
    linear_combination (1 - Real.cos (theta n)) * hx - Real.sin (theta n) * hy -
      (∑ i : ZMod n, X i) * hu
  · refine (mul_eq_zero.mp (show (2 - 2 * Real.cos (theta n)) *
      (∑ i : ZMod n, Y i) = 0 from ?_)).resolve_left hp.ne'
    linear_combination (1 - Real.cos (theta n)) * hy + Real.sin (theta n) * hx -
      (∑ i : ZMod n, Y i) * hu

/-- A zero-mean primitive of the centered edge vector. -/
theorem primitive (hn : 3 ≤ n) (d : ZMod n → ℝ) :
    ∃ y : ZMod n → ℝ, (∑ i, y i) = 0 ∧
      ∀ i, y i - y (i+1) = d i - (∑ j, d j) / (n : ℝ) := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have mean (v : ZMod n → ℝ) : (∑ i, (v i - (∑ j, v j) / (n : ℝ))) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ZMod.card,
      nsmul_eq_mul, mul_div_cancel₀ _ hn', sub_self]
  let f (i : ZMod n) := d i - (∑ j, d j) / (n : ℝ)
  let p (k : ℕ) := ∑ j ∈ Finset.range k, f j
  have hp : p n = 0 := by
    have hz : p n = ∑ i, f i := by
      refine Finset.sum_nbij' (fun j : ℕ => (j : ZMod n)) ZMod.val ?_ ?_ ?_ ?_ ?_
      · exact fun _ _ => Finset.mem_univ _
      · exact fun i _ => Finset.mem_range.mpr (ZMod.val_lt i)
      · exact fun _ h => ZMod.val_natCast_of_lt (Finset.mem_range.mp h)
      · exact fun i _ => ZMod.natCast_zmod_val i
      · exact fun _ _ => rfl
    rw [hz]
    exact mean d
  let v (i : ZMod n) := -p i.val
  refine ⟨fun i => v i - (∑ j, v j) / (n : ℝ), mean v, ?_⟩
  intro i
  have hstep : p (i+1).val = p i.val + f i := by
    have hi := ZMod.val_lt i
    have ht : p (i.val+1) = p i.val + f i := by
      unfold p
      rw [Finset.sum_range_succ, ZMod.natCast_zmod_val]
    rw [← ht, ZMod.val_add, ZMod.val_one_eq_one_mod, Nat.add_mod_mod]
    by_cases h : i.val + 1 < n
    · rw [Nat.mod_eq_of_lt h]
    rw [show i.val + 1 = n by omega, Nat.mod_self, hp]
    simp [p]
  change (v i - _) - (v (i+1) - _) = f i
  dsimp only [v]
  rw [hstep]
  ring

private theorem uniform_summation (x y : ZMod n → ℝ)
    (hx : ∀ i, (x i - x (i+1)) - (x (i-1) - x i) = lam n * x i) :
    (∑ i, (x i - x (i+1)) * (y i - y (i+1))) = lam n * ∑ i, x i * y i := by
  have hshift := Equiv.sum_comp (Equiv.addRight (1 : ZMod n))
    (fun i => (x (i-1) - x i) * y i)
  change (∑ i, (x (i+1-1) - x (i+1)) * y (i+1)) = _ at hshift
  simp only [add_sub_cancel_right] at hshift
  simp only [mul_sub, Finset.sum_sub_distrib]
  rw [hshift, ← Finset.sum_sub_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← sub_mul, hx, mul_assoc]

theorem uniform_X (y : ZMod n → ℝ) :
    (∑ i, (X i - X (i+1)) * (y i - y (i+1))) = lam n * ∑ i, X i * y i := by
  apply uniform_summation
  intro i
  rw [(trig_shift i).1, (trig_prev i).1]
  unfold lam
  ring

theorem uniform_Y (y : ZMod n → ℝ) :
    (∑ i, (Y i - Y (i+1)) * (y i - y (i+1))) = lam n * ∑ i, Y i * y i := by
  apply uniform_summation
  intro i
  rw [(trig_shift i).2, (trig_prev i).2]
  unfold lam
  ring

/-- Positive semidefiniteness is needed only on the hyperplane of mean zero. -/
theorem cs (w : ZMod n → ℝ) (g : ℝ) (hg : Lower w g) (x y : ZMod n → ℝ)
    (hx : ∑ i, x i = 0) (hy : ∑ i, y i = 0) :
    (B w g x y)^2 ≤ B w g x x * B w g y y := by
  have hpoly : ∀ t : ℝ,
      0 ≤ B w g x x * (t*t) + (2 * B w g x y) * t + B w g y y := by
    intro t
    have hz : (∑ i, (t * x i + y i)) = 0 := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, hx, hy, mul_zero, add_zero]
    have h := hg (fun i => t * x i + y i) hz
    refine h.trans_eq ?_
    simp only [B, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro i _
    ring
  have hd := discrim_le_zero hpoly
  unfold discrim at hd
  linarith

theorem chord (i : ZMod n) :
    (X i - X (i+1))^2 + (Y i - Y (i+1))^2 = lam n := by
  rw [(trig_shift i).1, (trig_shift i).2]
  unfold lam
  linear_combination (X i^2 + Y i^2) * Real.sin_sq_add_cos_sq (theta n)
    + (2 - 2 * Real.cos (theta n)) * XY_unit i

theorem energy_pair (w : ZMod n → ℝ) (g : ℝ) (hw : ∑ i, w i = (n:ℝ)) :
    B w g X X + B w g Y Y = (n:ℝ) * (lam n-g) := by
  have h1 (i : ZMod n) :
      w i * (X i - X (i+1)) * (X i - X (i+1)) +
      w i * (Y i - Y (i+1)) * (Y i - Y (i+1)) = w i * lam n := by
    rw [← chord i]
    ring
  have h2 (i : ZMod n) : X i * X i + Y i * Y i = 1 := by
    simpa only [sq] using XY_unit i
  unfold B
  rw [sub_add_sub_comm, ← mul_add, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  simp only [h1, h2, ← Finset.sum_mul, hw, Finset.sum_const, Finset.card_univ,
    ZMod.card, nsmul_eq_mul, mul_one]
  ring

/-- Every admissible lower bound lies below the regular-cycle value. -/
theorem gap_le (hn : 3 ≤ n) (w : ZMod n → ℝ) (g : ℝ)
    (hw : ∑ i, w i = (n : ℝ)) (hg : Lower w g) : g ≤ lam n := by
  have hp : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have h := add_nonneg (hg X (trig_zero hn).1) (hg Y (trig_zero hn).2)
  rw [energy_pair w g hw] at h
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right h hp)

section uniformProof
open ZMod Finset
open scoped ComplexConjugate

/-- Unnormalized complex Fourier coefficient of a real vector. -/
private noncomputable def frequency (x : ZMod n → ℝ) (k : ZMod n) : ℂ :=
  ∑ i, stdAddChar (-(i*k)) * (x i : ℂ)

private lemma frequency_invert (x : ZMod n → ℝ) (i : ZMod n) :
    ∑ k, stdAddChar (i*k) * frequency x k = (n : ℂ) * x i := by
  have orth (t : ZMod n) : ∑ k, stdAddChar (t*k) = if t = 0 then (n : ℂ) else 0 := by
    split_ifs with h
    · simp only [h, zero_mul, AddChar.map_zero_eq_one, sum_const, card_univ,
        ZMod.card, nsmul_eq_mul, mul_one]
    · exact AddChar.sum_eq_zero_of_ne_one (isPrimitive_stdAddChar n h)
  simp only [frequency, Finset.mul_sum, ← mul_assoc, ← AddChar.map_add_eq_mul,
    ← sub_eq_add_neg, ← sub_mul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, orth, sub_eq_zero, ite_mul, zero_mul, sum_ite_eq,
    mem_univ, ite_true]

private lemma frequency_conj (x : ZMod n → ℝ) (k : ZMod n) :
    conj (frequency x k) = ∑ i, stdAddChar (i*k) * (x i : ℂ) := by
  have h (a : ZMod n) : conj (stdAddChar (-a)) = stdAddChar a := by
    rw [stdAddChar_apply, AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj,
      starRingEnd_self_apply, stdAddChar_apply]
  simp only [frequency, map_sum, map_mul, h, Complex.conj_ofReal]

/-- Correlation with a translate, including the zero shift (Parseval). -/
private lemma real_correlation (x : ZMod n → ℝ) (j : ZMod n) :
    (∑ k, (stdAddChar (j*k)).re * Complex.normSq (frequency x k)) =
      (n : ℝ) * ∑ i, x i * x (i+j) := by
  have corr :
      (∑ k, stdAddChar (j*k) * (Complex.normSq (frequency x k) : ℂ)) =
        (n : ℂ) * ∑ i, (x i : ℂ) * x (i+j) := by
    calc
      _ = ∑ k, ∑ i, (x i : ℂ) * (stdAddChar ((i+j)*k) * frequency x k) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [← Complex.mul_conj, frequency_conj, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [add_mul, AddChar.map_add_eq_mul]
          ring
      _ = _ := by
          rw [Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.mul_sum, frequency_invert]
          ring
  simpa only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.natCast_re, Complex.natCast_im, mul_zero, zero_mul, sub_zero]
    using congrArg Complex.re corr

private lemma frequency_cos_le (hn : 3 ≤ n) (k : ZMod n) (hk : k ≠ 0) :
    (stdAddChar k).re ≤ Real.cos (theta n) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n from lt_of_lt_of_le (by decide) hn)
  have hθ : 0 ≤ theta n := by unfold theta; positivity
  have hfirst : (1 : ℝ) ≤ k.val := by exact_mod_cast (ZMod.val_pos.mpr hk)
  have hlast : (k.val : ℝ) + 1 ≤ n := by
    exact_mod_cast (show k.val + 1 ≤ n from k.val_lt)
  have hc : (stdAddChar k).re = Real.cos ((k.val : ℝ) * theta n) := by
    rw [stdAddChar_apply, ZMod.toCircle_eq_circleExp, Circle.coe_exp,
      Complex.exp_ofReal_mul_I_re]
    unfold theta
    congr 1
    ring
  have hlow : theta n ≤ (k.val : ℝ) * theta n := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hfirst hθ
  rw [hc]
  by_cases h : (k.val : ℝ) * theta n ≤ Real.pi
  · exact Real.cos_le_cos_of_nonneg_of_le_pi hθ h hlow
  · have hfull : (n : ℝ) * theta n = 2 * Real.pi := by
      unfold theta
      field_simp
    rw [← Real.cos_two_pi_sub ((k.val : ℝ) * theta n)]
    apply Real.cos_le_cos_of_nonneg_of_le_pi hθ (by linarith)
    linarith [mul_le_mul_of_nonneg_right hlast hθ]

private lemma one_step_bound (hn : 3 ≤ n) (x : ZMod n → ℝ) (hx : ∑ i, x i = 0) :
    ∑ i, x i * x (i+1) ≤ Real.cos (theta n) * ∑ i, x i * x i := by
  have hzero : frequency x 0 = 0 := by
    simp only [frequency, mul_zero, neg_zero, AddChar.map_zero_eq_one,
      one_mul, ← Complex.ofReal_sum, hx, Complex.ofReal_zero]
  have hsum :
      (∑ k, (stdAddChar (1*k)).re * Complex.normSq (frequency x k)) ≤
       ∑ k, Real.cos (theta n) * Complex.normSq (frequency x k) := by
    refine Finset.sum_le_sum fun k _ => ?_
    by_cases hk : k = 0
    · simp only [hk, hzero, Complex.normSq_zero, mul_zero, le_refl]
    · rw [one_mul]
      exact mul_le_mul_of_nonneg_right (frequency_cos_le hn k hk) (Complex.normSq_nonneg _)
  have hmass := real_correlation x 0
  simp only [zero_mul, AddChar.map_zero_eq_one, Complex.one_re, one_mul, add_zero] at hmass
  rw [real_correlation, ← Finset.mul_sum, hmass, mul_left_comm (Real.cos _)] at hsum
  exact le_of_mul_le_mul_left hsum (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n))

/-- The equal-weight cycle attains the bound for all cycle sizes. -/
theorem uniform (hn : 3 ≤ n) : Lower (fun _ : ZMod n => 1) (lam n) := by
  intro x hx
  have hshift : ∑ i, x (i+1) * x (i+1) = ∑ i, x i * x i :=
    Equiv.sum_comp (Equiv.addRight (1 : ZMod n)) (fun i => x i * x i)
  have hdiff (i : ZMod n) :
      1 * (x i - x (i+1)) * (x i - x (i+1)) =
        x i * x i + x (i+1) * x (i+1) - 2 * (x i * x (i+1)) := by ring
  unfold B lam
  simp only [hdiff, Finset.sum_sub_distrib, Finset.sum_add_distrib, hshift, ← Finset.mul_sum]
  linarith [one_step_bound hn x hx]

end uniformProof

section separationProof
open ZMod Finset
open scoped ComplexConjugate

private lemma frequency_orth_zero (x : ZMod n → ℝ)
    (hx : ∑ i, X i * x i = 0) (hy : ∑ i, Y i * x i = 0) :
    frequency x 1 = 0 ∧ frequency x (-1) = 0 := by
  have hxy (k : ZMod n) :
      (stdAddChar k).re = X k ∧ (stdAddChar k).im = Y k := by
    rw [stdAddChar_apply, ZMod.toCircle_eq_circleExp, Circle.coe_exp,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    unfold X Y theta
    constructor <;> congr 1 <;> ring
  have h : (∑ i, stdAddChar i * (x i : ℂ)) = 0 := by
    apply Complex.ext
    · simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, sub_zero, fun i : ZMod n => (hxy i).1, Complex.zero_re, hx]
    · simp only [Complex.im_sum, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, zero_add, fun i : ZMod n => (hxy i).2, Complex.zero_im, hy]
  constructor
  · apply (map_eq_zero_iff (starRingEnd ℂ) (starRingEnd ℂ).injective).mp
    rw [frequency_conj]
    simpa only [mul_one] using h
  · simp only [frequency, mul_neg, mul_one, neg_neg, h]

private lemma frequency_cos_separated (hn : 4 ≤ n) (k : ZMod n)
    (hk : k ≠ 0) (hk1 : k ≠ 1) (hkm : k ≠ -1) :
    (stdAddChar k).re ≤ 2 * Real.cos (theta n) - 1 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hθ : 0 ≤ theta n := by unfold theta; positivity
  have hfirst : (2 : ℝ) ≤ k.val := by
    have hv := ZMod.val_pos.mpr hk
    have h1 : k.val ≠ 1 := by
      intro h
      apply hk1
      rw [← ZMod.natCast_zmod_val k, h, Nat.cast_one]
    exact_mod_cast (show 2 ≤ k.val by omega)
  have hlast : (k.val : ℝ) + 2 ≤ n := by
    have hv := k.val_lt
    have hm : k.val + 1 ≠ n := by
      intro h
      apply hkm
      apply eq_neg_of_add_eq_zero_left
      calc
        k + 1 = ((k.val + 1 : ℕ) : ZMod n) := by simp
        _ = 0 := by rw [h, ZMod.natCast_self]
    exact_mod_cast (show k.val + 2 ≤ n by omega)
  have hc : (stdAddChar k).re = Real.cos ((k.val : ℝ) * theta n) := by
    rw [stdAddChar_apply, ZMod.toCircle_eq_circleExp, Circle.coe_exp,
      Complex.exp_ofReal_mul_I_re]
    unfold theta
    congr 1
    ring
  have hfull : (n : ℝ) * theta n = 2 * Real.pi := by
    unfold theta
    field_simp
  have hθ' : theta n ≤ Real.pi / 2 := by
    have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
    linarith [mul_le_mul_of_nonneg_right hn4 hθ]
  have hc0 := Real.cos_nonneg_of_mem_Icc (show theta n ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) from
    ⟨by linarith, hθ'⟩)
  refine le_trans ?_ (show Real.cos (2 * theta n) ≤ 2 * Real.cos (theta n) - 1 by
    rw [Real.cos_two_mul]
    nlinarith [Real.cos_le_one (theta n)])
  rw [hc]
  by_cases h : (k.val : ℝ) * theta n ≤ Real.pi
  · exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) h
      (mul_le_mul_of_nonneg_right hfirst hθ)
  · rw [← Real.cos_two_pi_sub ((k.val : ℝ) * theta n)]
    apply Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith)
    linarith [mul_le_mul_of_nonneg_right hlast hθ]

/-- Removing the constant and both first harmonics leaves a spectral gap
at least twice the fundamental one for every cycle of size at least four. -/
theorem separation (hn : 4 ≤ n) (x : ZMod n → ℝ) (hz : ∑ i, x i = 0)
    (hx : ∑ i, X i * x i = 0) (hy : ∑ i, Y i * x i = 0) :
    2 * lam n * (∑ i, x i * x i) ≤ ∑ i, (x i - x (i+1)) * (x i - x (i+1)) := by
  obtain ⟨hone, hminus⟩ := frequency_orth_zero x hx hy
  have hzero : frequency x 0 = 0 := by
    simp only [frequency, mul_zero, neg_zero, AddChar.map_zero_eq_one,
      one_mul, ← Complex.ofReal_sum, hz, Complex.ofReal_zero]
  have hsum :
      (∑ k, (stdAddChar (1*k)).re * Complex.normSq (frequency x k)) ≤
       ∑ k, (2 * Real.cos (theta n) - 1) * Complex.normSq (frequency x k) := by
    refine Finset.sum_le_sum fun k _ => ?_
    by_cases hk : k = 0
    · simp only [hk, hzero, Complex.normSq_zero, mul_zero, le_refl]
    by_cases hk1 : k = 1
    · simp only [hk1, hone, Complex.normSq_zero, mul_zero, le_refl]
    by_cases hkm : k = -1
    · simp only [hkm, hminus, Complex.normSq_zero, mul_zero, le_refl]
    rw [one_mul]
    exact mul_le_mul_of_nonneg_right (frequency_cos_separated hn k hk hk1 hkm)
      (Complex.normSq_nonneg _)
  have hmass := real_correlation x 0
  simp only [zero_mul, AddChar.map_zero_eq_one, Complex.one_re, one_mul, add_zero] at hmass
  rw [real_correlation, ← Finset.mul_sum, hmass, mul_left_comm (_ - _)] at hsum
  have hcorr := le_of_mul_le_mul_left hsum
    (show (0 : ℝ) < n by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n))
  have hshift : ∑ i, x (i+1) * x (i+1) = ∑ i, x i * x i :=
    Equiv.sum_comp (Equiv.addRight (1 : ZMod n)) (fun i => x i * x i)
  have hdiff (i : ZMod n) :
      (x i - x (i+1)) * (x i - x (i+1)) =
        x i * x i + x (i+1) * x (i+1) - 2 * (x i * x (i+1)) := by ring
  unfold lam
  simp only [hdiff, Finset.sum_sub_distrib, Finset.sum_add_distrib, hshift, ← Finset.mul_sum]
  linarith

end separationProof

section projection

/-- Reindexing one-step correlations compares the two signs of the angle. -/
private lemma step_correlation (u v : ZMod n → ℝ) :
    (∑ i, u (i+1) * v i) = ∑ i, u i * v (i-1) := by
  simpa only [Equiv.coe_addRight, add_sub_cancel_right] using
    Equiv.sum_comp (Equiv.addRight (1 : ZMod n)) (fun i => u i * v (i-1))

/-- The two regular-polygon coordinates are orthogonal with equal squared length. -/
theorem vertex_moments (hn : 3 ≤ n) :
    (∑ i : ZMod n, X i ^ 2) = (n : ℝ) / 2 ∧
    (∑ i : ZMod n, Y i ^ 2) = (n : ℝ) / 2 ∧
    (∑ i : ZMod n, X i * Y i) = 0 := by
  have hs : Real.sin (theta n) ≠ 0 := by
    have hp : 0 < theta n := by unfold theta; positivity
    have h2 : 2 < (n : ℝ) := by exact_mod_cast (show 2 < n by omega)
    have hl : theta n < Real.pi := by
      apply (div_lt_iff₀ (by linarith : (0 : ℝ) < n)).mpr
      linarith [mul_lt_mul_of_pos_left h2 Real.pi_pos]
    exact (Real.sin_pos_of_pos_of_lt_pi hp hl).ne'
  have h (u : ZMod n → ℝ) :
      (∑ i, (u (i+1) * X i - u i * X (i-1))) = 0 := by
    rw [Finset.sum_sub_distrib, step_correlation, sub_self]
  have hxy (i : ZMod n) :
      X (i+1) * X i - X i * X (i-1) = -2 * Real.sin (theta n) * (X i * Y i) := by
    rw [(trig_shift i).1, (trig_prev i).1]
    ring
  have hxx (i : ZMod n) :
      Y (i+1) * X i - Y i * X (i-1) = Real.sin (theta n) * (X i^2 - Y i^2) := by
    rw [(trig_shift i).2, (trig_prev i).1]
    ring
  have h1 := h X
  simp only [hxy, ← Finset.mul_sum] at h1
  have h2 := h Y
  simp only [hxx, ← Finset.mul_sum, Finset.sum_sub_distrib] at h2
  have hsums := (mul_eq_zero.mp h2).resolve_left hs
  have htot : (∑ i : ZMod n, X i ^ 2) + (∑ i : ZMod n, Y i ^ 2) = n := by
    rw [← Finset.sum_add_distrib]
    simp only [XY_unit, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one]
  exact ⟨by linarith, by linarith, (mul_eq_zero.mp h1).resolve_left
    (mul_ne_zero (by norm_num) hs)⟩

/-- Summation by parts for a pure first harmonic. -/
private lemma first_difference_pair (u v : ZMod n → ℝ)
    (he : ∀ i, 2*u i - u (i+1) - u (i-1) = lam n * u i) :
    (∑ i, (u i - u (i+1)) * (v i - v (i+1))) = lam n * ∑ i, u i * v i := by
  have hr : (∑ i, u (i+1) * v (i+1)) = ∑ i, u i * v i :=
    Equiv.sum_comp (Equiv.addRight (1 : ZMod n)) (fun i => u i * v i)
  have h : (∑ i, u i * v (i+1)) = ∑ i, u (i-1) * v i := by
    simpa only [mul_comm] using step_correlation v u
  have he' (i : ZMod n) : lam n * (u i * v i) =
      u i*v i + u i*v i - u (i+1)*v i - u (i-1)*v i := by
    rw [← mul_assoc, ← he i]
    ring
  rw [Finset.mul_sum]
  simp only [he', sub_mul, mul_sub, Finset.sum_sub_distrib, Finset.sum_add_distrib, hr, h]
  ring

theorem edge_moments (hn : 3 ≤ n) :
    (∑ i : ZMod n, (X i - X (i+1))^2) = (n : ℝ) * lam n / 2 ∧
    (∑ i : ZMod n, (Y i - Y (i+1))^2) = (n : ℝ) * lam n / 2 ∧
    (∑ i : ZMod n, (X i - X (i+1)) * (Y i - Y (i+1))) = 0 := by
  have hx (i : ZMod n) : 2*X i - X (i+1) - X (i-1) = lam n * X i := by
    rw [(trig_shift i).1, (trig_prev i).1]
    unfold lam
    ring
  have hy (i : ZMod n) : 2*Y i - Y (i+1) - Y (i-1) = lam n * Y i := by
    rw [(trig_shift i).2, (trig_prev i).2]
    unfold lam
    ring
  obtain ⟨h1, h2, h3⟩ := vertex_moments hn
  simp only [sq] at h1 h2 ⊢
  rw [first_difference_pair X X hx, first_difference_pair Y Y hy, first_difference_pair X Y hx,
    h1, h2, h3]
  exact ⟨by ring, by ring, mul_zero _⟩

private lemma two_projections (b u v : ZMod n → ℝ) (d : ℝ) (hd : 0 < d)
    (hu : ∑ i, u i ^ 2 = d) (hv : ∑ i, v i ^ 2 = d) (huv : ∑ i, u i * v i = 0) :
    (∑ i, b i * u i)^2 + (∑ i, b i * v i)^2 ≤ d * (∑ i, b i ^ 2) := by
  let a := ∑ i, b i * u i
  let c := ∑ i, b i * v i
  have hsq (i : ZMod n) :
      (d * b i - a * u i - c * v i)^2 =
      d^2 * b i^2 + a^2 * u i^2 + c^2 * v i^2 - (2*d*a) * (b i * u i)
        - (2*d*c) * (b i * v i) + (2*a*c) * (u i * v i) := by ring
  have h : 0 ≤ ∑ i, (d * b i - a * u i - c * v i)^2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  simp only [hsq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    hu, hv, huv] at h
  apply le_of_mul_le_mul_left _ hd
  dsimp only [a, c] at h
  linarith only [h]

/-- The polygon edge vectors form a tight frame in the plane. -/
theorem isotropy (hn : 3 ≤ n) (b : ZMod n → ℝ) :
    (∑ i, b i * (X i - X (i+1)))^2 + (∑ i, b i * (Y i - Y (i+1)))^2 ≤
      (n:ℝ) * lam n / 2 * (∑ i, b i ^ 2) := by
  obtain ⟨hx, hy, hxy⟩ := edge_moments hn
  have hp : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  exact two_projections b (fun i => X i - X (i+1)) (fun i => Y i - Y (i+1)) _
    (div_pos (mul_pos hp (lam_bounds hn).1) (by norm_num)) hx hy hxy

end projection

private theorem double_zero (hn : 3 ≤ n) :
    (∑ i : ZMod n, (X i ^ 2 - Y i ^ 2)) = 0 ∧
    (∑ i : ZMod n, 2 * X i * Y i) = 0 := by
  obtain ⟨hx, hy, hxy⟩ := vertex_moments hn
  constructor
  · rw [Finset.sum_sub_distrib, hx, hy, sub_self]
  · simp only [mul_assoc, ← Finset.mul_sum, hxy, mul_zero]

private theorem mixed_estimate (w : ZMod n → ℝ) (g W : ℝ)
    (hg : Lower w g) (h0 : 0 ≤ g) (hW : ∀ i, w i ≤ W) (hp : 0 < W)
    (x y : ZMod n → ℝ) (hx : ∑ i, x i = 0) (hy : ∑ i, y i = 0) :
    2 * B w g x y ≤ W * B w g x x + ∑ i, (y i - y (i+1))^2 := by
  have hb : B w g y y ≤ W * ∑ i, (y i - y (i+1))^2 := by
    unfold B
    refine le_trans (sub_le_self _ (mul_nonneg h0
      (Finset.sum_nonneg (fun i _ => mul_self_nonneg _)))) ?_
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [mul_assoc, ← sq]
    exact mul_le_mul_of_nonneg_right (hW i) (sq_nonneg _)
  have htest := hg (fun i => W*x i - y i) (by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hx, hy, mul_zero, sub_zero])
  have hid : B w g (fun i => W*x i - y i) (fun i => W*x i - y i) =
      W^2 * B w g x x - 2*W * B w g x y + B w g y y := by
    simp only [B, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro i _
    ring
  rw [hid] at htest
  apply le_of_mul_le_mul_left _ hp
  linarith only [hb, htest]

private theorem directional_estimate (hn : 3 ≤ n) (w : ZMod n → ℝ) (g W : ℝ)
    (hg : Lower w g) (h0 : 0 ≤ g) (hW : ∀ i, w i ≤ W) (hp : 0 < W)
    (x : ZMod n → ℝ) (hx : ∑ i, x i = 0)
    (hu : ∀ y : ZMod n → ℝ,
     (∑ i, (x i - x (i+1)) * (y i - y (i+1))) = lam n * ∑ i, x i * y i) :
    let r := fun i => x i - x (i+1)
    let b := fun i => w i - 1
    (∑ i, b i ^ 2 * r i ^ 2) - (∑ i, b i * r i)^2 / (n : ℝ) +
        (2 * (lam n - g) / lam n) * (∑ i, b i * r i ^ 2) ≤ W * B w g x x := by
  intro r b
  let d := fun i => b i * r i
  let m := (∑ i, d i) / (n : ℝ)
  obtain ⟨y, hy, hd⟩ := primitive hn d
  let v := fun i => y i - y (i+1)
  have hv (i : ZMod n) : v i = d i - m := hd i
  have hz (z : ZMod n → ℝ) : (∑ i, (z i - z (i+1))) = 0 := by
    have hs : (∑ i, z (i+1)) = ∑ i, z i := Equiv.sum_comp (Equiv.addRight (1 : ZMod n)) z
    rw [Finset.sum_sub_distrib, hs, sub_self]
  have hr : (∑ i, r i) = 0 := hz x
  have ht : (∑ i, v i) = 0 := hz y
  have hrd : (∑ i, r i * v i) = ∑ i, b i * r i ^ 2 := by
    calc
      _ = (∑ i, b i * r i ^ 2) - m * ∑ i, r i := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro i _
        rw [hv]
        dsimp only [d]
        ring
      _ = _ := by rw [hr, mul_zero, sub_zero]
  have hdv : (∑ i, d i * v i) = ∑ i, v i ^ 2 := by
    calc
      _ = (∑ i, v i ^ 2) + m * ∑ i, v i := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        rw [hv]
        ring
      _ = _ := by rw [ht, mul_zero, add_zero]
  have hvv : (∑ i, v i ^ 2) = (∑ i, b i ^ 2 * r i ^ 2) - (∑ i, b i * r i)^2 / (n : ℝ) := by
    rw [← hdv]
    calc
      _ = (∑ i, b i ^ 2 * r i ^ 2) - m * ∑ i, d i := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro i _
        rw [hv]
        dsimp only [d]
        ring
      _ = _ := by dsimp only [m, d]; ring
  have hxy : B w g x y = (∑ i, v i ^ 2) + (lam n - g) * (∑ i, x i * y i) := by
    have hpair : (∑ i, w i * (x i - x (i+1)) * (y i - y (i+1))) =
        (∑ i, d i * v i) + (∑ i, r i * v i) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      dsimp only [d, r, b, v]
      ring
    have hu' : (∑ i, r i * v i) = lam n * ∑ i, x i * y i := hu y
    unfold B
    rw [hpair, hdv, hu']
    ring
  have hs : (∑ i, b i * r i ^ 2) = lam n * ∑ i, x i * y i := hrd.symm.trans (hu y)
  have hc : 2 * B w g x y ≤ W * B w g x x + ∑ i, v i ^ 2 :=
    mixed_estimate w g W hg h0 hW hp x y hx hy
  rw [hxy] at hc
  rw [← hvv, hs, ← mul_assoc, div_mul_cancel₀ _ (lam_bounds hn).1.ne']
  linarith only [hc]

/-- Inverse stability controlled by the largest permitted edge weight. -/
theorem bounded (hn : 3 ≤ n) (w : ZMod n → ℝ) (g W : ℝ)
    (hw : ∑ i, w i = (n:ℝ)) (hg : Lower w g) (h0 : 0 ≤ g) (hW : ∀ i, w i ≤ W) :
    lam n * (∑ i, (w i - 1)^2) ≤ 2 * W * (n:ℝ) * (lam n - g) := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hp : 0 < W := by
    have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hW i)
    rw [hw, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul] at h
    exact pos_of_mul_pos_right (hn'.trans_le h) hn'.le
  let b := fun i => w i - 1
  let r := fun i : ZMod n => X i - X (i+1)
  let s := fun i : ZMod n => Y i - Y (i+1)
  have hx := directional_estimate hn w g W hg h0 hW hp X (trig_zero hn).1 uniform_X
  have hy := directional_estimate hn w g W hg h0 hW hp Y (trig_zero hn).2 uniform_Y
  have hc := add_le_add hx hy
  change ((∑ i, b i ^ 2 * r i ^ 2) - (∑ i, b i * r i)^2 / (n : ℝ) +
        (2 * (lam n - g) / lam n) * (∑ i, b i * r i ^ 2)) +
      ((∑ i, b i ^ 2 * s i ^ 2) - (∑ i, b i * s i)^2 / (n : ℝ) +
        (2 * (lam n - g) / lam n) * (∑ i, b i * s i ^ 2)) ≤ _ at hc
  have hsum (u : ZMod n → ℝ) :
      (∑ i, u i * r i ^ 2) + (∑ i, u i * s i ^ 2) = lam n * ∑ i, u i := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [← mul_add, mul_comm, show r i ^ 2 + s i ^ 2 = lam n from chord i]
  have hb : (∑ i, b i) = 0 := by
    dsimp only [b]
    rw [Finset.sum_sub_distrib, hw, Finset.sum_const, Finset.card_univ, ZMod.card,
      nsmul_eq_mul, mul_one, sub_self]
  have hm : (∑ i, b i * r i)^2 / (n : ℝ) + (∑ i, b i * s i)^2 / (n : ℝ) ≤
      lam n / 2 * ∑ i, b i ^ 2 := by
    rw [← add_div, div_le_iff₀ hn']
    exact (isotropy hn b).trans_eq (by ring)
  rw [add_add_add_comm, ← mul_add, hsum b, hb, mul_zero, mul_zero, add_zero,
    sub_add_sub_comm, hsum (fun i => b i ^ 2), ← mul_add, energy_pair w g hw] at hc
  change lam n * (∑ i, b i ^ 2) ≤ _
  linarith only [hm, hc]

/- The third harmonic cannot be constant once the cycle has more than three
vertices. In this range the first step has nonnegative cosine. -/
omit [NeZero n] in
private theorem third_gap_pos (hn : 4 ≤ n) : 0 < 2 - 2 * Real.cos (3 * theta n) := by
  have hn' : 4 ≤ (n : ℝ) := by exact_mod_cast hn
  have hn₀ : 0 < (n : ℝ) := by linarith
  have ht : 0 ≤ theta n := by unfold theta; positivity
  have ht' : theta n ≤ Real.pi / 2 := by
    apply (div_le_iff₀ hn₀).mpr
    linarith [mul_le_mul_of_nonneg_left hn' Real.pi_pos.le]
  have hc := Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [Real.pi_pos]) ht'
  have hp := (lam_bounds (n := n) (by omega)).1
  unfold lam at hp
  rw [Real.cos_three_mul]
  convert mul_pos hp (sq_pos_of_pos (show 0 < 1 + 2 * Real.cos (theta n) by linarith)) using 1
  ring

private theorem third_zero (hn : 4 ≤ n) :
    (∑ i : ZMod n, Real.cos (3 * (i.val * theta n))) = 0 ∧
    (∑ i : ZMod n, Real.sin (3 * (i.val * theta n))) = 0 := by
  let u (i : ZMod n) := Real.cos (3 * (i.val * theta n))
  let v (i : ZMod n) := Real.sin (3 * (i.val * theta n))
  have hc (i : ZMod n) :
      u (i+1) = u i * Real.cos (3 * theta n) - v i * Real.sin (3 * theta n) := by
    have h := rotate_eval i (fun t => Real.cos (3 * t)) (by
      intro t
      rw [show 3 * (t + 2 * Real.pi) =
        3 * t + 2 * Real.pi + 2 * Real.pi + 2 * Real.pi by ring]
      simp only [Real.cos_add_two_pi])
    unfold u v
    rw [h, mul_add, Real.cos_add]
  have hs (i : ZMod n) :
      v (i+1) = v i * Real.cos (3 * theta n) + u i * Real.sin (3 * theta n) := by
    have h := rotate_eval i (fun t => Real.sin (3 * t)) (by
      intro t
      rw [show 3 * (t + 2 * Real.pi) =
        3 * t + 2 * Real.pi + 2 * Real.pi + 2 * Real.pi by ring]
      simp only [Real.sin_add_two_pi])
    unfold u v
    rw [h, mul_add, Real.sin_add]
  have hr (f : ZMod n → ℝ) : (∑ i, f i) = ∑ i, f (i + 1) :=
    (Equiv.sum_comp (Equiv.addRight (1 : ZMod n)) f).symm
  have hx := hr u
  have hy := hr v
  simp only [hc, Finset.sum_sub_distrib, ← Finset.sum_mul] at hx
  simp only [hs, Finset.sum_add_distrib, ← Finset.sum_mul] at hy
  have hp := third_gap_pos hn
  have hu := Real.sin_sq_add_cos_sq (3 * theta n)
  change (∑ i, u i) = 0 ∧ (∑ i, v i) = 0
  constructor
  · refine (mul_eq_zero.mp (show (2 - 2 * Real.cos (3 * theta n)) *
      (∑ i, u i) = 0 from ?_)).resolve_left hp.ne'
    linear_combination (1 - Real.cos (3 * theta n)) * hx - Real.sin (3 * theta n) * hy -
      (∑ i, u i) * hu
  · refine (mul_eq_zero.mp (show (2 - 2 * Real.cos (3 * theta n)) *
      (∑ i, v i) = 0 from ?_)).resolve_left hp.ne'
    linear_combination (1 - Real.cos (3 * theta n)) * hy + Real.sin (3 * theta n) * hx -
      (∑ i, v i) * hu

private theorem cubic_vanish (hn : 4 ≤ n) (a b : ℝ) :
    (∑ i : ZMod n, X i * (a * X i + b * Y i)^2) = 0 := by
  have h (i : ZMod n) :
      X i * (a * X i + b * Y i)^2 =
        ((3*a^2+b^2)/4) * X i + (a*b/2) * Y i +
        ((a^2-b^2)/4) * Real.cos (3 * (i.val * theta n)) +
        (a*b/2) * Real.sin (3 * (i.val * theta n)) := by
    rw [Real.cos_three_mul, Real.sin_three_mul]
    change X i * (a * X i + b * Y i)^2 =
      ((3*a^2+b^2)/4) * X i + (a*b/2) * Y i +
      ((a^2-b^2)/4) * (4 * X i ^ 3 - 3 * X i) +
      (a*b/2) * (3 * Y i - 4 * Y i ^ 3)
    linear_combination (b^2 * X i + 2*a*b * Y i) * XY_unit i
  obtain ⟨hu,hv⟩ := third_zero hn
  obtain ⟨hx,hy⟩ := trig_zero (n := n) (by omega)
  simp only [h, Finset.sum_add_distrib, ← Finset.mul_sum, hx, hy, hu, hv, mul_zero, add_zero]

/-- The first-harmonic weight perturbation contributes zero to the energy
of every first-harmonic test vector. -/
theorem no_cubic (hn : 4 ≤ n) (a b : ℝ) :
    (∑ i : ZMod n, X i * (a * (X i - X (i+1)) + b * (Y i - Y (i+1))) ^ 2) = 0 := by
  let c := Real.cos (theta n)
  let s := Real.sin (theta n)
  have h (i : ZMod n) : a * (X i - X (i+1)) + b * (Y i - Y (i+1)) =
      (a * (1-c) - b*s) * X i + (a*s + b * (1-c)) * Y i := by
    rw [(trig_shift i).1, (trig_shift i).2]
    dsimp only [c,s]
    ring
  simp only [h]
  exact cubic_vanish hn _ _

private theorem wave_point (t c u v : ℝ) (ht : |t| ≤ 1/4) (hc : |c| ≤ 1) :
    (1-4*t^2)*(u*u) + (1/2)*(v*v) + 2*(u*v) + t*(c*u^2)
      ≤ (1+t*c)*(u+v)*(u+v) := by
  have h : |t*c| ≤ 1/4 := by
    rw [abs_mul]
    exact (mul_le_mul ht hc (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have h2 : 0 ≤ 1-c^2 := by
    have e := abs_le.mp hc
    nlinarith [e.1, e.2]
  have hv := mul_nonneg (sub_nonneg.mpr (abs_le.mp h).1) (sq_nonneg v)
  have hu := mul_nonneg h2 (sq_nonneg (2*t*u))
  linarith only [hv, hu, sq_nonneg (2*t*c*u + v/2)]

private theorem wave_gram (hn : 3 ≤ n) :
    (∑ i : ZMod n, X i * X i) = (n:ℝ)/2 ∧
    (∑ i : ZMod n, Y i * Y i) = (n:ℝ)/2 ∧
    (∑ i : ZMod n, X i * Y i) = 0 := by
  obtain ⟨hd, hxy⟩ := double_zero hn
  have hs : (∑ i : ZMod n, (X i ^ 2 + Y i ^ 2)) = (n:ℝ) := by
    simp only [XY_unit, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one]
  simp only [sq, Finset.sum_sub_distrib, Finset.sum_add_distrib] at hd hs
  simp only [mul_assoc, ← Finset.mul_sum] at hxy
  exact ⟨by linarith only [hd,hs], by linarith only [hd,hs], by linarith only [hxy]⟩

private theorem wave_split (hn : 3 ≤ n) (x : ZMod n → ℝ) (hx : ∑ i, x i = 0) :
    ∃ (a b : ℝ) (y : ZMod n → ℝ), (∀ i, x i = a * X i + b * Y i + y i) ∧
    (∑ i, y i) = 0 ∧ (∑ i, X i * y i) = 0 ∧ (∑ i, Y i * y i) = 0 := by
  let a := (∑ i, X i * x i) / ((n:ℝ)/2)
  let b := (∑ i, Y i * x i) / ((n:ℝ)/2)
  have hpos : (n:ℝ)/2 ≠ 0 := by positivity
  obtain ⟨hx2, hy2, hxy⟩ := wave_gram hn
  have hyx : (∑ i : ZMod n, Y i * X i) = 0 := by simpa only [mul_comm] using hxy
  obtain ⟨hsx, hsy⟩ := trig_zero hn
  refine ⟨a, b, fun i => x i - (a * X i + b * Y i), fun i => by ring, ?_, ?_, ?_⟩
  · rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      hsx, hsy, hx, mul_zero, mul_zero, add_zero, sub_zero]
  · simp only [mul_sub, mul_add, mul_left_comm (X _) a, mul_left_comm (X _) b,
      Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hx2, hxy]
    rw [mul_zero, add_zero, show a * ((n:ℝ)/2) = _ from div_mul_cancel₀ _ hpos, sub_self]
  · simp only [mul_sub, mul_add, mul_left_comm (Y _) a, mul_left_comm (Y _) b,
      Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hyx, hy2]
    rw [mul_zero, zero_add, show b * ((n:ℝ)/2) = _ from div_mul_cancel₀ _ hpos, sub_self]

private theorem wave_uniform (a b : ℝ) (z v : ZMod n → ℝ)
    (hz : ∀ i, z i = a * X i + b * Y i) :
    (∑ i, (z i - z (i+1)) * (v i - v (i+1))) = lam n * ∑ i, z i * v i := by
  rw [show (∑ i, (z i - z (i+1)) * (v i - v (i+1))) =
      a * ∑ i, (X i - X (i+1)) * (v i - v (i+1)) +
      b * ∑ i, (Y i - Y (i+1)) * (v i - v (i+1)) from ?_]
  · rw [uniform_X, uniform_Y]
    simp only [hz, add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  · rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [hz, hz]
    ring

/-- Along the first-harmonic weight perturbation, the admissible spectral gap
loses at most four times the squared amplitude, relative to the uniform gap. -/
theorem wave_lower (hn : 4 ≤ n) (t : ℝ) (ht : |t| ≤ 1/4) :
    Lower (fun i : ZMod n => 1 + t*X i) ((1-4*t^2)*lam n) := by
  intro x hx
  have hn' : 3 ≤ n := by omega
  obtain ⟨a,b,y,hx',hy,hyx,hyy⟩ := wave_split hn' x hx
  let z (i : ZMod n) := a * X i + b * Y i
  have hz : ∀ i, z i = a * X i + b * Y i := fun _ => rfl
  have hsum : ∀ i, x i = z i + y i := hx'
  have hzy : (∑ i, z i * y i) = 0 := by
    simp only [hz, add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum, hyx, hyy,
      mul_zero, add_zero]
  have hnorm : (∑ i, x i * x i) = (∑ i, z i * z i) + ∑ i, y i * y i := by
    calc
      _ = (∑ i, z i * z i) + (∑ i, y i * y i) + 2 * ∑ i, z i * y i := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl ?_
        intro i _
        rw [hsum]
        ring
      _ = _ := by rw [hzy, mul_zero, add_zero]
  have he := wave_uniform a b z z hz
  have hm := wave_uniform a b z y hz
  rw [hzy, mul_zero] at hm
  have hd : ∀ i, z i - z (i+1) =
      a * (X i - X (i+1)) + b * (Y i - Y (i+1)) := by
    intro i
    rw [hz, hz]
    ring
  have hcube : (∑ i, X i * (z i - z (i+1))^2) = 0 := by
    simp only [hd]
    exact no_cubic hn a b
  have hp (i : ZMod n) :
      (1-4*t^2) * ((z i - z (i+1)) * (z i - z (i+1))) +
      (1/2) * ((y i - y (i+1)) * (y i - y (i+1))) +
      2 * ((z i - z (i+1)) * (y i - y (i+1))) +
      t * (X i * (z i - z (i+1))^2) ≤
      (1 + t * X i) * (x i - x (i+1)) * (x i - x (i+1)) := by
    rw [show x i - x (i+1) = (z i - z (i+1)) + (y i - y (i+1)) by
      rw [hsum, hsum]; ring]
    exact wave_point t (X i) _ _ ht (Real.abs_cos_le_one _)
  have hall := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hp i)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
    he, hm, hcube] at hall
  have hsep := separation hn y hy hyx hyy
  have hypos : 0 ≤ ∑ i, y i * y i := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have hp' := mul_nonneg (sq_nonneg t) (mul_nonneg (lam_bounds hn').1.le hypos)
  unfold B
  rw [hnorm]
  linarith only [hall,hsep,hp']

/-- The cosine family stays in the required range, with exact mean and variance. -/
theorem wave_data (hn : 4 ≤ n) (t : ℝ) (ht : |t| ≤ 1/4) :
    (∀ i : ZMod n, 3/4 ≤ 1 + t*X i ∧ 1 + t*X i ≤ 5/4) ∧
    (∑ i : ZMod n, (1 + t * X i)) = (n:ℝ) ∧
    (∑ i : ZMod n, (1 + t * X i - 1)^2) = (n:ℝ) * t^2 / 2 := by
  have hn' : 3 ≤ n := by omega
  refine ⟨?_,?_,?_⟩
  · intro i
    have h : |t * X i| ≤ 1/4 * 1 := by
      rw [abs_mul]
      exact mul_le_mul ht (Real.abs_cos_le_one _) (abs_nonneg _) (by norm_num)
    obtain ⟨h₁,h₂⟩ := abs_le.mp h
    constructor <;> linarith
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum, (trig_zero hn').1]
    simp [ZMod.card]
  · simp only [add_sub_cancel_left, mul_pow, ← Finset.mul_sum, (vertex_moments hn').1]
    ring

/-- The same two quadratic constants work for every length starting at four. -/
theorem wave_quadratic (hn : 4 ≤ n) (t : ℝ) (ht : |t| ≤ 1/4) :
    Lower (fun i : ZMod n => 1 + t*X i) ((1-4*t^2)*lam n) ∧
    ∀ g : ℝ, Lower (fun i : ZMod n => 1 + t*X i) g → g ≤ (1-t^2/5)*lam n := by
  refine ⟨wave_lower hn t ht, ?_⟩
  intro g hg
  have hn' : 3 ≤ n := by omega
  rcases wave_data hn t ht with ⟨hw, hs, hv⟩
  by_cases h0 : 0 ≤ g
  · have h := bounded hn' _ g (5/4) hs hg h0 (fun i => (hw i).2)
    rw [hv] at h
    apply le_of_mul_le_mul_left _ (show 0 < (n:ℝ) by positivity)
    linarith only [h]
  · have hp : 0 ≤ 1 - t^2/5 := by
      obtain ⟨a,b⟩ := abs_le.mp ht
      nlinarith
    exact (not_le.mp h0).le.trans (mul_nonneg hp (lam_bounds hn').1.le)


private theorem energy_components (hn : 3 ≤ n) (w : ZMod n → ℝ) (g : ℝ) :
    let u := ∑ i, w i * (X i^2 - Y i^2)
    let v := ∑ i, w i * (2 * X i * Y i)
    B w g X X - B w g Y Y = -lam n * (Real.cos (theta n)*u - Real.sin (theta n)*v) ∧
    2 * B w g X Y = -lam n * (Real.sin (theta n)*u + Real.cos (theta n)*v) := by
  intro u v
  let c := Real.cos (theta n)
  let s := Real.sin (theta n)
  have hcs : s^2 + c^2 = 1 := Real.sin_sq_add_cos_sq (theta n)
  have h₁ : B w g X X - B w g Y Y = -lam n * (c*u - s*v) := by
    calc
      _ = -lam n * (c*u - s*v) - g * (∑ i : ZMod n, (X i^2 - Y i^2)) := by
        dsimp only [u, v, B]
        simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl ?_
        intro i _
        rw [(trig_shift i).1, (trig_shift i).2]
        unfold lam
        dsimp only [c, s] at hcs ⊢
        linear_combination -w i * (X i^2 - Y i^2) * hcs
      _ = _ := by rw [(double_zero hn).1, mul_zero, sub_zero]
  have h₂ : 2 * B w g X Y = -lam n * (s*u + c*v) := by
    calc
      _ = -lam n * (s*u + c*v) - g * (∑ i : ZMod n, 2 * X i * Y i) := by
        dsimp only [u, v, B]
        rw [mul_sub 2, ← mul_assoc 2 g]
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl ?_
        intro i _
        rw [(trig_shift i).1, (trig_shift i).2]
        unfold lam
        dsimp only [c, s] at hcs ⊢
        linear_combination -w i * (2*X i*Y i) * hcs
      _ = _ := by rw [(double_zero hn).2, mul_zero, sub_zero]
  exact ⟨h₁, h₂⟩

private theorem energy_anisotropy (hn : 3 ≤ n) (w : ZMod n → ℝ) (g : ℝ) :
    let u := ∑ i, w i * (X i^2 - Y i^2)
    let v := ∑ i, w i * (2 * X i * Y i)
    (B w g X X - B w g Y Y)^2 + (2 * B w g X Y)^2 = lam n ^ 2 * (u^2 + v^2) := by
  intro u v
  let c := Real.cos (theta n)
  let s := Real.sin (theta n)
  have hcs : s^2 + c^2 = 1 := Real.sin_sq_add_cos_sq (theta n)
  obtain ⟨h₁, h₂⟩ := energy_components hn w g
  change B w g X X - B w g Y Y = -lam n * (c*u - s*v) at h₁
  change 2 * B w g X Y = -lam n * (s*u + c*v) at h₂
  rw [h₁, h₂]
  linear_combination lam n ^ 2 * (u^2 + v^2) * hcs

/-- The second harmonic of the edge weights is bounded linearly in the deficit.
This detects imbalance even when the sum of weights is fixed. -/
theorem second_harmonic (hn : 3 ≤ n) (w : ZMod n → ℝ) (g : ℝ)
    (hw : ∑ i, w i = (n:ℝ)) (hg : Lower w g) :
    lam n ^ 2 * ((∑ i, w i * (X i^2 - Y i^2))^2 + (∑ i, w i * (2 * X i * Y i))^2)
      ≤ ((n:ℝ) * (lam n - g))^2 := by
  have hc := cs w g hg X Y (trig_zero hn).1 (trig_zero hn).2
  have he := energy_anisotropy hn w g
  dsimp only at he
  rw [← he, ← energy_pair w g hw]
  linarith only [hc]

private noncomputable def U (i : ZMod n) : ℝ := X i ^ 2 - Y i ^ 2

section linearCase
open ZMod

/-- The fourth harmonic contributes zero except on the square, where it
contributes a full extra half of the mass. -/
private theorem second_mass :
    (n:ℝ)/2 ≤ ∑ i : ZMod n, U i ^ 2 := by
  have hd (i : ZMod n) : (stdAddChar (4*i)).re = 2 * U i ^ 2 - 1 := by
    have hxy : (stdAddChar i).re = X i ∧ (stdAddChar i).im = Y i := by
      rw [stdAddChar_apply, ZMod.toCircle_eq_circleExp, Circle.coe_exp,
        Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
      unfold X Y theta
      constructor <;> congr 1 <;> ring
    rw [show 4*i = (i+i)+(i+i) by ring]
    simp only [AddChar.map_add_eq_mul, Complex.mul_re, Complex.mul_im, hxy.1, hxy.2, U]
    linear_combination -(X i^2 + Y i^2 + 1) * XY_unit i
  have hp : 0 ≤ ∑ i : ZMod n, (stdAddChar (4*i)).re := by
    rw [← Complex.re_sum]
    by_cases h : (4 : ZMod n) = 0
    · simp [h, AddChar.map_zero_eq_one]
    · have hz : (∑ i : ZMod n, stdAddChar (4*i)) = 0 :=
        AddChar.sum_eq_zero_of_ne_one (isPrimitive_stdAddChar n h)
      rw [hz]
      simp
  simp only [hd, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one] at hp
  linarith only [hp]

/-- A second-harmonic perturbation lowers the optimal gap by between
half and all of |t| times the uniform value. -/
theorem linear_family (hn : 3 ≤ n) (t : ℝ) (ht : |t| ≤ 1) :
    let w : ZMod n → ℝ := fun i => 1 + t * (X i ^ 2 - Y i ^ 2)
    (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = (n : ℝ) ∧
    Lower w ((1 - |t|) * lam n) ∧
    ∀ g : ℝ, Lower w g → g ≤ (1 - |t|/2) * lam n := by
  intro w
  have hmin (i : ZMod n) : 1 - |t| ≤ w i := by
    have h : |U i| ≤ 1 := by
      unfold U
      rw [abs_le]
      constructor <;> linarith only [XY_unit i, sq_nonneg (X i), sq_nonneg (Y i)]
    have hh : |t * U i| ≤ |t| := by
      rw [abs_mul]
      simpa using mul_le_mul_of_nonneg_left h (abs_nonneg t)
    change 1 - |t| ≤ 1 + t * U i
    linarith only [(abs_le.mp hh).1]
  have hzero : (∑ i : ZMod n, U i) = 0 := (double_zero hn).1
  have hw : (∑ i, w i) = (n : ℝ) := by
    change (∑ i : ZMod n, (1 + t * U i)) = (n : ℝ)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hzero]
    simp [ZMod.card]
  refine ⟨fun i => le_trans (sub_nonneg.mpr ht) (hmin i), hw, ?_, ?_⟩
  · intro x hx
    have hh := mul_nonneg (sub_nonneg.mpr ht) (uniform hn x hx)
    apply hh.trans
    unfold B
    rw [mul_sub, ← mul_assoc (1 - |t|) (lam n), Finset.mul_sum]
    refine sub_le_sub (Finset.sum_le_sum ?_) le_rfl
    intro i _
    simpa only [sq, one_mul, mul_assoc] using
      mul_le_mul_of_nonneg_right (hmin i) (sq_nonneg (x i - x (i+1)))
  · intro g hg
    have hp : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
    have hl := (lam_bounds hn).1
    let M := ∑ i : ZMod n, U i ^ 2
    have hu : (∑ i, w i * (X i ^ 2 - Y i ^ 2)) = t * M := by
      change (∑ i : ZMod n, (1 + t * U i) * U i) = t * M
      simp only [add_mul, one_mul, mul_assoc, Finset.sum_add_distrib, hzero,
        zero_add, ← Finset.mul_sum, M, sq]
    have hb := second_harmonic hn w g hw hg
    rw [hu] at hb
    have hs : (lam n * (|t| * M)) ^ 2 ≤ ((n:ℝ)*(lam n-g)) ^ 2 := by
      rw [mul_pow, mul_pow, sq_abs, ← mul_pow t M]
      exact le_trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _))
        (sq_nonneg _)) hb
    have h₁ := le_of_sq_le_sq hs (mul_nonneg hp.le (sub_nonneg.mpr (gap_le hn w g hw hg)))
    have h₂ : lam n * (|t| * ((n:ℝ)/2)) ≤ lam n * (|t| * M) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left second_mass (abs_nonneg _)) hl.le
    apply le_of_mul_le_mul_left _ hp
    linarith only [h₂.trans h₁]

end linearCase

/-- The supremum of the admissible variational lower bounds. -/
noncomputable def gap (w : ZMod n → ℝ) : ℝ := sSup {g : ℝ | Lower w g}

/-- The supremum is itself admissible and dominates every admissible value. -/
theorem gap_spec (hn : 3 ≤ n) (w : ZMod n → ℝ) (hw : ∑ i, w i = (n:ℝ))
    (h : ∃ g : ℝ, Lower w g) :
    Lower w (gap w) ∧ ∀ g : ℝ, Lower w g → g ≤ gap w := by
  have hb : BddAbove {g : ℝ | Lower w g} :=
    ⟨lam n, fun g hg => gap_le hn w g hw hg⟩
  refine ⟨?_, fun _ hg => le_csSup hb hg⟩
  intro x hx
  have hs : 0 ≤ ∑ i, x i * x i :=
    Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  rcases hs.eq_or_lt with hz | hp
  · obtain ⟨g, hg⟩ := h
    simpa only [B, ← hz, mul_zero] using hg x hx
  · unfold B gap
    apply sub_nonneg.mpr
    apply (le_div_iff₀ hp).mp
    have hne : {g : ℝ | Lower w g}.Nonempty := h
    apply csSup_le hne
    intro g hg
    change Lower w g at hg
    exact (le_div_iff₀ hp).mpr (sub_nonneg.mp (hg x hx))


/-- When n is odd, doubling the indices permutes the edges, taking the
first-harmonic profile to the second-harmonic profile. -/
theorem permute_wave (hn : Odd n) (t : ℝ) :
    ∃ σ : Equiv.Perm (ZMod n), (∀ i, σ i = 2 * i) ∧
      ∀ i, 1 + t * (X i ^ 2 - Y i ^ 2) = 1 + t * X (σ i) := by
  have hi : Function.Injective (fun i : ZMod n => 2*i) := by
    intro a b h
    change 2*a = 2*b at h
    apply sub_eq_zero.mp
    apply (ZMod.add_self_eq_zero_iff_eq_zero hn).mp
    rw [← two_mul, mul_sub, h, sub_self]
  have hdouble (i : ZMod n) : 1 + t * (X i ^ 2 - Y i ^ 2) = 1 + t * X (2*i) := by
    have hxy (k : ZMod n) :
        (ZMod.stdAddChar k).re = X k ∧ (ZMod.stdAddChar k).im = Y k := by
      rw [ZMod.stdAddChar_apply, ZMod.toCircle_eq_circleExp, Circle.coe_exp,
        Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
      unfold X Y theta
      constructor <;> congr 1 <;> ring
    rw [← (hxy (2*i)).1, two_mul, AddChar.map_add_eq_mul, Complex.mul_re, (hxy i).1, (hxy i).2]
    ring
  exact ⟨Equiv.ofBijective (fun i : ZMod n => 2*i) (Finite.injective_iff_bijective.mp hi),
    fun _ => rfl, hdouble⟩


/-- The same edge weights in two orders. Both gaps are positive, both losses
are positive, and their ratio lies between 1/(8t) and 5/t. -/
theorem loss_comparison (hn : 5 ≤ n) (ho : Odd n) (t : ℝ) (hp : 0 < t) (ht : t ≤ 1/4) :
    let w : ZMod n → ℝ := fun i => 1 + t * X i
    (∑ i, w i) = (n:ℝ) ∧ (∀ i, 0 < w i ∧ |w i - 1| ≤ t) ∧
    0 < gap w ∧ gap w < lam n ∧
    ∃ σ : Equiv.Perm (ZMod n), (∀ i, σ i = 2 * i) ∧
      0 < gap (w ∘ σ) ∧ gap (w ∘ σ) < lam n ∧
      lam n - gap w ≤ 8*t*(lam n - gap (w ∘ σ)) ∧
      t*(lam n - gap (w ∘ σ)) ≤ 5*(lam n - gap w) := by
  intro w
  have h3 : 3 ≤ n := by omega
  have h4 : 4 ≤ n := by omega
  have ha : |t| ≤ 1/4 := by rwa [abs_of_pos hp]
  have hL := (lam_bounds h3).1
  obtain ⟨hpos, hw, _⟩ := wave_data h4 t ha
  obtain ⟨hlo, hhi⟩ := wave_quadratic h4 t ha
  obtain ⟨hvalid, hsup⟩ := gap_spec h3 w hw ⟨_, hlo⟩
  have h1 : (1-4*t^2)*lam n ≤ gap w := hsup _ hlo
  have h2 : gap w ≤ (1-t^2/5)*lam n := hhi _ hvalid
  obtain ⟨σ, hσ, hperm⟩ := permute_wave ho t
  have hfun : (fun i : ZMod n => 1 + t * (X i ^ 2 - Y i ^ 2)) = w ∘ σ := funext hperm
  have hlin := linear_family h3 t (by linarith only [ha])
  dsimp only at hlin
  rw [abs_of_pos hp, hfun] at hlin
  obtain ⟨_, hw', hlo', hhi'⟩ := hlin
  obtain ⟨hvalid', hsup'⟩ := gap_spec h3 (w ∘ σ) hw' ⟨_, hlo'⟩
  have h3' : (1-t)*lam n ≤ gap (w ∘ σ) := hsup' _ hlo'
  have h4' : gap (w ∘ σ) ≤ (1-t/2)*lam n := hhi' _ hvalid'
  refine ⟨hw, ?_, ?_, ?_, σ, hσ, ?_, ?_, ?_, ?_⟩
  · intro i
    refine ⟨lt_of_lt_of_le (by norm_num : (0:ℝ) < 3/4) (hpos i).1, ?_⟩
    change |1 + t * X i - 1| ≤ t
    rw [add_sub_cancel_left, abs_mul, abs_of_pos hp]
    exact mul_le_of_le_one_right hp.le (Real.abs_cos_le_one _)
  · exact lt_of_lt_of_le (mul_pos (by nlinarith : 0 < 1-4*t^2) hL) h1
  · linarith only [h2, mul_pos (sq_pos_of_pos hp) hL]
  · exact lt_of_lt_of_le (mul_pos (by linarith : 0 < 1-t) hL) h3'
  · linarith only [h4', mul_pos hp hL]
  · linarith only [h1, mul_le_mul_of_nonneg_left h4' hp.le]
  · linarith only [h2, mul_le_mul_of_nonneg_left h3' hp.le]

/-- No finite factor controls the loss after permuting a given set of weights,
even in an arbitrarily small neighbourhood of the unit weights. -/
theorem unbounded_reordering (hn : 5 ≤ n) (ho : Odd n) (K δ : ℝ) (hK : 0 < K) (hδ : 0 < δ) :
    ∃ (w : ZMod n → ℝ) (σ : Equiv.Perm (ZMod n)),
      (∀ i, σ i = 2 * i) ∧ (∑ i, w i) = (n:ℝ) ∧ (∀ i, 0 < w i ∧ |w i - 1| < δ) ∧
      0 < gap w ∧ gap w < lam n ∧ 0 < gap (w ∘ σ) ∧ gap (w ∘ σ) < lam n ∧
      K * (lam n - gap w) < lam n - gap (w ∘ σ) := by
  let t := min (min (1/4) (δ/2)) (1/(16*K))
  have hp : 0 < t := lt_min (lt_min (by norm_num) (by positivity)) (by positivity)
  have ht : t ≤ 1/4 := (min_le_left _ _).trans (min_le_left _ _)
  have hd : t < δ := lt_of_le_of_lt ((min_le_left _ _).trans (min_le_right _ _)) (by linarith)
  have hc : t ≤ 1/(16*K) := min_le_right _ _
  have hsmall : K * (8*t) < 1 := by
    linarith only [(le_div_iff₀ (by positivity : 0 < 16*K)).mp hc]
  let w : ZMod n → ℝ := fun i => 1 + t * X i
  obtain ⟨hw, hclose, h1, h2, σ, hσ, h3, h4, h5, _⟩ := loss_comparison hn ho t hp ht
  refine ⟨w, σ, hσ, hw, fun i => ⟨(hclose i).1, (hclose i).2.trans_lt hd⟩,
    h1, h2, h3, h4, ?_⟩
  calc
    K * (lam n - gap w) ≤ K * (8*t*(lam n - gap (w ∘ σ))) :=
      mul_le_mul_of_nonneg_left h5 hK.le
    _ < lam n - gap (w ∘ σ) := by
      rw [← mul_assoc]
      exact mul_lt_of_lt_one_left (sub_pos.mpr h4) hsmall

/-- One tenth of a percent in edge amplitude guarantees a loss factor of at
least 125 between these two orderings of a pentagon. -/
theorem pentagon_125 :
    let w : ZMod 5 → ℝ := fun i => 1 + (1/1000) * X i
    (∑ i, w i) = 5 ∧ (∀ i, |w i - 1| ≤ 1/1000) ∧
    ∃ σ : Equiv.Perm (ZMod 5), (∀ i, σ i = 2 * i) ∧
      0 < lam 5 - gap w ∧ 125 * (lam 5 - gap w) ≤ lam 5 - gap (w ∘ σ) ∧
      0 < gap (w ∘ σ) := by
  intro w
  obtain ⟨hw, hclose, _, h2, σ, hσ, h3, _, h5, _⟩ := loss_comparison
    (n := 5) le_rfl (by decide) (1/1000) (by norm_num) (by norm_num)
  refine ⟨by simpa [w] using hw, fun i => (hclose i).2, σ, hσ, sub_pos.mpr h2, ?_, h3⟩
  change lam 5 - gap w ≤ 8*(1/1000)*(lam 5 - gap (w ∘ σ)) at h5
  linarith only [h5]

end CycleOrder

#print axioms CycleOrder.gap_spec
#print axioms CycleOrder.permute_wave
#print axioms CycleOrder.loss_comparison
#print axioms CycleOrder.unbounded_reordering
#print axioms CycleOrder.pentagon_125
