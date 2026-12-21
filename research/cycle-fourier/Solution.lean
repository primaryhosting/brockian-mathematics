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
# Spectral rigidity and the second harmonic on weighted cycles

Vertices are residues modulo n. Weight w i is on the edge from i to i+1.
The gap is specified variationally on the subspace of zero mean.
-/
namespace CycleStudy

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

noncomputable def probe (j i : ZMod n) : ℝ := (if i = j then 1 else 0) - 1/(n:ℝ)

theorem probe_sum (j : ZMod n) : ∑ i, probe j i = 0 := by
  unfold probe
  have h : (n : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne n)
  rw [Finset.sum_sub_distrib]
  simp [ZMod.card, h]

/-- Pairing with a centered indicator extracts exactly the local residual. -/
theorem probe_mixed (w : ZMod n → ℝ) (g : ℝ) (x : ZMod n → ℝ) (hx : ∑ i, x i = 0) (j : ZMod n) :
    B w g x (probe j) =
      w j * (x j - x (j+1)) + w (j-1) * (x j - x (j-1)) - g * x j := by
  have hsum : (∑ i, x i * probe j i) = x j := by
    simp only [probe, mul_sub, mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib]
    rw [← Finset.sum_mul, hx]
    simp
  unfold B
  rw [hsum]
  have hstep (i : ZMod n) : i+1 = j ↔ i = j-1 := eq_sub_iff_add_eq.symm
  have hp (i : ZMod n) : probe j i - probe j (i+1) =
      (if i=j then 1 else 0) - (if i=j-1 then 1 else 0) := by
    unfold probe
    simp only [hstep]
    ring
  simp only [hp, mul_sub _ (ite _ _ _), mul_ite, mul_one, mul_zero,
    Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, sub_add_cancel]
  ring

theorem centered_at (hn : 3 ≤ n) (w : ZMod n → ℝ) (g : ℝ) (j : ZMod n) :
    B w g (probe j) (probe j) = w j + w (j-1) - (1-1/(n:ℝ))*g := by
  rw [probe_mixed w g _ (probe_sum j) j]
  have h1 : (1 : ZMod n) ≠ 0 := by
    intro h
    have hv := congrArg ZMod.val h
    rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega), ZMod.val_zero] at hv
    contradiction
  have hp : j+1 ≠ j := by simpa only [ne_eq, add_eq_left] using h1
  have hm : j-1 ≠ j := by intro h; exact h1 (sub_eq_self.mp h)
  simp only [probe, ite_true, ite_eq_right hp, ite_eq_right hm]
  ring

theorem probe_trace (hn : 3 ≤ n) (w : ZMod n → ℝ) (g : ℝ) (hw : ∑ i, w i = (n:ℝ)) :
    (∑ i, B w g (probe i) (probe i)) = 2*(n:ℝ) - ((n:ℝ)-1)*g := by
  have h : (n : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne n)
  have hp : (∑ i, w (i-1)) = ∑ i, w i := Equiv.sum_comp (Equiv.subRight (1 : ZMod n)) w
  simp only [centered_at hn, Finset.sum_sub_distrib, Finset.sum_add_distrib, hp, hw,
    Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  field_simp
  ring

/-- Second harmonics have zero mean. The proof adds the forward and backward
shifts, so the argument also applies to the alternating mode of a square. -/
private theorem double_zero (hn : 3 ≤ n) :
    (∑ i : ZMod n, (X i ^ 2 - Y i ^ 2)) = 0 ∧
    (∑ i : ZMod n, 2 * X i * Y i) = 0 := by
  let d := 2 * (Real.cos (theta n)^2 - Real.sin (theta n)^2)
  have hd : 0 < 2 - d := by
    obtain ⟨hl, hu⟩ := lam_bounds hn
    have hp := mul_pos hl (sub_pos.mpr hu)
    unfold lam at hp
    dsimp only [d]
    linarith only [hp, Real.sin_sq_add_cos_sq (theta n)]
  have hz (f : ZMod n → ℝ) (hf : ∀ i, f (i+1) + f (i-1) = d * f i) :
      (∑ i, f i) = 0 := by
    have hs : (∑ i, (f (i+1) + f (i-1))) = ∑ i, d * f i :=
      Finset.sum_congr rfl (fun i _ => hf i)
    have ha : (∑ i, f (i+1)) = ∑ i, f i := Equiv.sum_comp (Equiv.addRight (1 : ZMod n)) f
    have hb : (∑ i, f (i-1)) = ∑ i, f i := Equiv.sum_comp (Equiv.subRight (1 : ZMod n)) f
    rw [Finset.sum_add_distrib, ha, hb, ← Finset.mul_sum] at hs
    exact (mul_eq_zero.mp (show (2-d)*(∑ i, f i) = 0 by linarith only [hs])).resolve_left hd.ne'
  constructor
  · apply hz (fun i => X i ^ 2 - Y i ^ 2)
    intro i
    rw [(trig_shift i).1, (trig_shift i).2, (trig_prev i).1, (trig_prev i).2]
    dsimp only [d]
    ring
  · apply hz (fun i => 2 * X i * Y i)
    intro i
    rw [(trig_shift i).1, (trig_shift i).2, (trig_prev i).1, (trig_prev i).2]
    dsimp only [d]
    ring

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
private noncomputable def V (i : ZMod n) : ℝ := 2 * X i * Y i
private noncomputable def R (i : ZMod n) : ℝ :=
  Real.cos (theta n) * U i + Real.sin (theta n) * V i
private noncomputable def S (i : ZMod n) : ℝ :=
  Real.cos (theta n) * V i - Real.sin (theta n) * U i

/-- Double-angle coordinates, rotated back by one step. -/
private theorem edge_sum (i : ZMod n) :
    R i + R (i+1) = 2 * Real.cos (theta n) * U i ∧
    S i + S (i+1) = 2 * Real.cos (theta n) * V i := by
  unfold R S U V
  rw [(trig_shift i).1, (trig_shift i).2]
  constructor
  · linear_combination (Real.cos (theta n)*(X i^2 - Y i^2) -
      Real.sin (theta n)*(2*X i*Y i)) * Real.sin_sq_add_cos_sq (theta n)
  · linear_combination (Real.sin (theta n)*(X i^2 - Y i^2) +
      Real.cos (theta n)*(2*X i*Y i)) * Real.sin_sq_add_cos_sq (theta n)

private theorem moments_zero (hn : 3 ≤ n) :
    (∑ i : ZMod n, R i) = 0 ∧ (∑ i : ZMod n, S i) = 0 := by
  obtain ⟨hu, hv⟩ := double_zero hn
  change (∑ i : ZMod n, U i) = 0 at hu
  change (∑ i : ZMod n, V i) = 0 at hv
  simp only [R, S, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    hu, hv, mul_zero, add_zero, sub_zero, and_self]

/-- A centered weighted degree paired with the rotated coordinate isolates
the corresponding second harmonic of the edges. -/
private theorem pair_degree (w f q : ZMod n → ℝ) (d : ℝ) (hf : ∑ i, f i = 0)
    (hr : ∀ i, f i + f (i+1) = 2 * Real.cos (theta n) * q i) :
    (∑ i, (w i + w (i-1) - d) * f i) = 2 * Real.cos (theta n) * ∑ i, w i * q i := by
  have ha : (∑ i, w (i-1) * f i) = ∑ i, w i * f (i+1) := by
    have h := Equiv.sum_comp (Equiv.addRight (1 : ZMod n)) (fun i => w (i-1) * f i)
    simpa only [Equiv.coe_addRight, add_sub_cancel_right] using h.symm
  simp only [sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [ha, ← Finset.mul_sum, hf, mul_zero, sub_zero, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [← mul_add, hr]
  ring

/-- Take a first harmonic with equal heights at j−1 and j. -/
private noncomputable def crest (j i : ZMod n) : ℝ :=
  (X j + X (j-1)) * X i + (Y j + Y (j-1)) * Y i

private theorem crest_zero (hn : 3 ≤ n) (j : ZMod n) : (∑ i, crest j i) = 0 := by
  simp only [crest, Finset.sum_add_distrib, ← Finset.mul_sum,
    (trig_zero hn).1, (trig_zero hn).2, mul_zero, add_zero]

private theorem crest_data (j : ZMod n) :
    crest j j = 1 + Real.cos (theta n) ∧ crest j j - crest j (j-1) = 0 ∧
    crest j j - crest j (j+1) = (1 + Real.cos (theta n)) * lam n := by
  unfold crest
  refine ⟨?_, ?_, ?_⟩
  · rw [(trig_prev j).1, (trig_prev j).2]
    linear_combination (1 + Real.cos (theta n)) * XY_unit j
  · linear_combination XY_unit j - XY_unit (j-1)
  · rw [(trig_prev j).1, (trig_prev j).2, (trig_shift j).1, (trig_shift j).2]
    unfold lam
    linear_combination (X j^2+Y j^2) * Real.sin_sq_add_cos_sq (theta n) +
      (1 + Real.cos (theta n)) * (2 - 2*Real.cos (theta n)) * XY_unit j

private theorem quad_expand (w : ZMod n → ℝ) (g a b : ℝ) :
    B w g (fun i => a * X i + b * Y i) (fun i => a * X i + b * Y i) =
      a^2 * B w g X X + b^2 * B w g Y Y + a*b*(2*B w g X Y) := by
  simp only [B, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro i _
  ring

private theorem quad_coords (a b m c s x y : ℝ) (hc : s^2+c^2=1) (hx : x^2+y^2=1) :
    (x+(x*c+y*s))^2*a + (y+(y*c-x*s))^2*b + (x+(x*c+y*s))*(y+(y*c-x*s))*m =
      (1+c)*((a+b) + (c*(x^2-y^2)+s*(2*x*y))*(a-b) +
        (c*(2*x*y)-s*(x^2-y^2))*m) := by
  linear_combination (1+c)*(a+b)*hx + (y^2*a+x^2*b-x*y*m)*hc

private theorem crest_energy (w : ZMod n → ℝ) (g : ℝ) (j : ZMod n) :
    B w g (crest j) (crest j) =
      (1+Real.cos (theta n))*((B w g X X+B w g Y Y) +
       R j * (B w g X X-B w g Y Y) + S j * (2*B w g X Y)) := by
  unfold crest
  rw [quad_expand, (trig_prev j).1, (trig_prev j).2]
  exact quad_coords _ _ _ _ _ _ _ (Real.sin_sq_add_cos_sq (theta n)) (XY_unit j)

/-- Sum of products of the paired Rayleigh forms. The Fourier correction
comes from cancellation of the two mixed terms at the second harmonic. -/
private theorem crest_pair_sum (hn : 3 ≤ n) (w : ZMod n → ℝ) (g : ℝ)
    (hw : ∑ i, w i = (n:ℝ)) :
    let u := ∑ i, w i * (X i^2 - Y i^2)
    let v := ∑ i, w i * (2 * X i * Y i)
    (∑ i, B w g (crest i) (crest i) * B w g (probe i) (probe i)) =
      (1 + Real.cos (theta n)) * ((n:ℝ)*(lam n-g) * (2*(n:ℝ)-((n:ℝ)-1)*g) -
      2 * Real.cos (theta n)^2 * lam n * (u^2+v^2)) := by
  intro u v
  let c := Real.cos (theta n)
  let s := Real.sin (theta n)
  let D : ZMod n → ℝ := fun i => B w g (probe i) (probe i)
  have hR : (∑ i, D i * R i) = 2*c*u := by
    simp only [D, centered_at hn]
    exact pair_degree w R U _ (moments_zero hn).1 (fun i => (edge_sum i).1)
  have hS : (∑ i, D i * S i) = 2*c*v := by
    simp only [D, centered_at hn]
    exact pair_degree w S V _ (moments_zero hn).2 (fun i => (edge_sum i).2)
  have hf (a b d : ℝ) :
      (∑ i, (1+c)*((a + R i*b) + S i*d) * D i) =
        (1+c)*(a * (∑ i, D i) + b * (∑ i, D i * R i) + d * (∑ i, D i * S i)) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro i _
    ring
  obtain ⟨h₁, h₂⟩ := energy_components hn w g
  change B w g X X - B w g Y Y = -lam n * (c*u - s*v) at h₁
  change 2 * B w g X Y = -lam n * (s*u + c*v) at h₂
  have hD : (∑ i, D i) = 2*(n:ℝ)-((n:ℝ)-1)*g := probe_trace hn w g hw
  simp only [crest_energy]
  rw [hf, hD, hR, hS, h₁, h₂, energy_pair w g hw]
  dsimp only [c]
  ring

private theorem crest_squares (w : ZMod n → ℝ) (L g : ℝ) (hw : ∑ i, w i = (n:ℝ)) :
    (∑ i, (L*w i - g)^2) = L^2 * (∑ i, (w i - 1)^2) + (n:ℝ)*(L-g)^2 := by
  have hi (i : ZMod n) :
      (L*w i-g)^2 = L^2*(w i-1)^2 + 2*L*(L-g)*(w i-1) + (L-g)^2 := by ring
  have hz : (∑ i, (w i-1)) = 0 := by rw [Finset.sum_sub_distrib, hw]; simp [ZMod.card]
  simp only [hi, Finset.sum_add_distrib, ← Finset.mul_sum, hz, mul_zero, add_zero,
    Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]

/-- A single inverse estimate controls both total variance and second-harmonic
imbalance. The extra squared term measures the uniform shift of the gap. -/
theorem fourier_stability (hn : 3 ≤ n) (w : ZMod n → ℝ) (g : ℝ)
    (hw : ∑ i, w i = (n:ℝ)) (hg : Lower w g) :
    (1 + Real.cos (theta n)) *
      (lam n ^ 2 * (∑ i, (w i - 1)^2) + (n:ℝ)*(lam n-g)^2) +
      2 * Real.cos (theta n)^2 * lam n *
        ((∑ i, w i * (X i^2 - Y i^2))^2 + (∑ i, w i * (2 * X i * Y i))^2) ≤
      (n:ℝ)*(lam n-g) * (2*(n:ℝ)-((n:ℝ)-1)*g) := by
  have local_cs (j : ZMod n) :
      (1 + Real.cos (theta n))^2 * (lam n*w j - g)^2 ≤
        B w g (crest j) (crest j) * B w g (probe j) (probe j) := by
    have hc := cs w g hg _ _ (crest_zero hn j) (probe_sum j)
    obtain ⟨h₀, h₁, h₂⟩ := crest_data j
    rw [probe_mixed w g _ (crest_zero hn j), h₁, h₂, h₀] at hc
    exact le_trans (le_of_eq (by ring)) hc
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun j _ => local_cs j)
  have hh := crest_pair_sum hn w g hw
  dsimp only at hh
  rw [← Finset.mul_sum, crest_squares w _ g hw, hh] at hsum
  have hp : 0 < 1 + Real.cos (theta n) := by
    have hu := (lam_bounds hn).2
    unfold lam at hu
    linarith
  rw [← le_sub_iff_add_le]
  apply le_of_mul_le_mul_left _ hp
  rw [← mul_assoc, ← sq]
  exact hsum

/-- Even signed edge weights of mean one can attain the regular bound only
when they are all one. -/
theorem rigid (hn : 3 ≤ n) (w : ZMod n → ℝ) (hw : ∑ i, w i = (n:ℝ)) :
    Lower w (lam n) ↔ ∀ i, w i = 1 := by
  constructor
  · intro hg i
    obtain ⟨hl, hu⟩ := lam_bounds hn
    have hc : 0 < 1 + Real.cos (theta n) := by unfold lam at hu; linarith
    have h := fourier_stability hn w (lam n) hw hg
    rw [sub_self, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero, zero_mul] at h
    have hv : lam n^2 * (∑ j, (w j - 1)^2) ≤ 0 := by
      apply nonpos_of_mul_nonpos_right _ hc
      exact le_trans (le_add_of_nonneg_right (by positivity)) h
    have hs : (w i - 1)^2 ≤ ∑ j, (w j - 1)^2 :=
      Finset.single_le_sum (f := fun j => (w j - 1)^2) (fun j _ => sq_nonneg _)
        (Finset.mem_univ i)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm
      (hs.trans (nonpos_of_mul_nonpos_right hv (pow_pos hl 2))) (sq_nonneg _)))
  · intro h
    rw [show w = (fun _ => 1) from funext h]
    exact uniform hn

/-- The first harmonic has zero mean on the pentagon. The two pairs of
equal abscissae give the quadratic equation for the angle cosine. -/
theorem pentagon_quadratic :
    4 * Real.cos (theta 5)^2 + 2 * Real.cos (theta 5) - 1 = 0 := by
  have x0 : X (0 : ZMod 5) = 1 := by simp [X]
  have y0 : Y (0 : ZMod 5) = 0 := by simp [Y]
  have x1 : X (1 : ZMod 5) = Real.cos (theta 5) := by
    simpa only [zero_add, x0, y0, one_mul, zero_mul, sub_zero] using (trig_shift (0 : ZMod 5)).1
  have y1 : Y (1 : ZMod 5) = Real.sin (theta 5) := by
    simpa only [zero_add, x0, y0, one_mul, zero_mul] using (trig_shift (0 : ZMod 5)).2
  have x4 : X (4 : ZMod 5) = Real.cos (theta 5) := by
    have h := (trig_prev (0 : ZMod 5)).1
    rw [show (0:ZMod 5)-1 = 4 by decide, x0, y0] at h
    simpa using h
  have y4 : Y (4 : ZMod 5) = -Real.sin (theta 5) := by
    have h := (trig_prev (0 : ZMod 5)).2
    rw [show (0:ZMod 5)-1 = 4 by decide, x0, y0] at h
    simpa using h
  have h2 := (trig_shift (1 : ZMod 5)).1
  have h3 := (trig_prev (4 : ZMod 5)).1
  rw [show (1:ZMod 5)+1 = 2 by decide, x1, y1] at h2
  rw [show (4:ZMod 5)-1 = 3 by decide, x4, y4] at h3
  have hs := (trig_zero (show 3 ≤ 5 by decide)).1
  have hs := (Fin.sum_univ_five (fun i : Fin 5 => X (n:=5) i)).symm.trans hs
  change X (0:ZMod 5) + X (1:ZMod 5) + X (2:ZMod 5) +
      X (3:ZMod 5) + X (4:ZMod 5) = 0 at hs
  rw [x0, x1, h2, h3, x4] at hs
  linarith only [hs, Real.sin_sq_add_cos_sq (theta 5)]

private theorem pentagon_coefficient :
    (1 + Real.cos (theta 5)) * lam 5 ^ 2 = 5/2 := by
  unfold lam
  linear_combination (Real.cos (theta 5) - 3/2) * pentagon_quadratic

private theorem pentagon_correction :
    2 * Real.cos (theta 5)^2 * lam 5 = (4 * lam 5 - 5)/2 := by
  have h := pentagon_coefficient
  unfold lam at h ⊢
  linarith only [h]

/-- The coefficient detecting the second harmonic on the pentagon is strictly positive. -/
theorem pentagon_correction_pos : 0 < (4 * lam 5 - 5)/5 := by
  have hn : Real.cos (theta 5) ≠ 0 := by
    intro h
    have hh := pentagon_quadratic
    rw [h] at hh
    norm_num at hh
  have hp := mul_pos (mul_pos (show (0:ℝ) < 2 by norm_num) (sq_pos_of_ne_zero hn))
    (lam_bounds (show 3 ≤ 5 by decide)).1
  linarith only [hp, pentagon_correction]

/-- On five edges the second harmonic gives an additional nonnegative
term in the normalized variance estimate. -/
theorem pentagon_sharpened (w : ZMod 5 → ℝ) (g : ℝ)
    (hw : ∑ i, w i = 5) (hg : Lower w g) :
    (∑ i, (w i-1)^2) + 5*(1-g/lam 5)^2 +
      ((4 * lam 5 - 5)/5) *
        ((∑ i, w i * (X i^2 - Y i^2))^2 + (∑ i, w i * (2 * X i * Y i))^2) ≤
    (20 - 8*g) * (lam 5 - g) := by
  have h := fourier_stability (show 3 ≤ 5 by decide) w g (by simpa using hw) hg
  have hn : lam 5 ≠ 0 := (lam_bounds (show 3 ≤ 5 by decide)).1.ne'
  have he : (1 + Real.cos (theta 5)) * (5*(lam 5-g)^2) = (5/2)*(5*(1-g/lam 5)^2) := by
    rw [← pentagon_coefficient]
    field_simp
  norm_num only [Nat.cast_ofNat] at h
  rw [mul_add, ← mul_assoc, pentagon_coefficient, he, pentagon_correction] at h
  linarith only [h]

/-- The cycle constant at five vertices equals three minus the golden ratio. -/
theorem pentagon_value : lam 5 = (5 - Real.sqrt 5)/2 := by
  have hpos : 0 < Real.cos (theta 5) := by
    apply Real.cos_pos_of_mem_Ioo
    unfold theta
    norm_num
    constructor <;> linarith [Real.pi_pos]
  have hs : (1 + 4*Real.cos (theta 5))^2 = 5 := by
    linear_combination 4 * pentagon_quadratic
  have he : Real.sqrt 5 = 1 + 4*Real.cos (theta 5) := by
    calc
      _ = Real.sqrt ((1 + 4*Real.cos (theta 5))^2) := congrArg Real.sqrt hs.symm
      _ = _ := Real.sqrt_sq (by positivity)
  rw [he]
  unfold lam
  ring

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

end CycleStudy

#print axioms CycleStudy.uniform
#print axioms CycleStudy.gap_le
#print axioms CycleStudy.second_harmonic
#print axioms CycleStudy.fourier_stability
#print axioms CycleStudy.rigid
#print axioms CycleStudy.pentagon_correction_pos
#print axioms CycleStudy.pentagon_sharpened
#print axioms CycleStudy.pentagon_value
#print axioms CycleStudy.linear_family
