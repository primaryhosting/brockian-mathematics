module
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FinCases

@[expose] public section

/-!
# Spectral stability for coupled systems

The symmetric comparison matrix has diagonal a,c and off-diagonal −b.
Every uncertainty radius is absolute, entrywise and symmetric. The forcing
vector is held fixed. Paper applications take the displayed comparison
bounds in arXiv:2612.30255v1 (5.25) as inputs.
-/

namespace Coupled

noncomputable def quad (a b c x y : ℝ) : ℝ := a*x^2 - 2*b*x*y + c*y^2

noncomputable def det (a b c : ℝ) : ℝ := a*c - b^2

noncomputable def least (a b c : ℝ) : ℝ :=
  (a + c - Real.sqrt ((a-c)^2 + 4*b^2))/2

def box (a b c d u v w : ℝ) : Prop :=
  |u-a| ≤ d ∧ |v-b| ≤ d ∧ |w-c| ≤ d

def safe (a b c s d : ℝ) : Prop :=
  ∀ u v w : ℝ, box a b c d u v w →
    ∀ x y : ℝ, s*(x^2+y^2) ≤ quad u v w x y

noncomputable def dx (a b c j k : ℝ) : ℝ := (c*j+b*k)/det a b c
noncomputable def dy (a b c j k : ℝ) : ℝ := (b*j+a*k)/det a b c

noncomputable def gain (a b c j k x y : ℝ) : ℝ := j*x+k*y-quad a b c x y / 2

noncomputable def budget (a b c j k : ℝ) : ℝ :=
  (c*j^2+2*b*j*k+a*k^2)/(2*det a b c)

def limits (a b c j k p q h d : ℝ) : Prop :=
  ∀ u v w : ℝ, box a b c d u v w →
    (∀ x y : ℝ, 0 ≤ x → 0 ≤ y → u*x-v*y ≤ j → w*y-v*x ≤ k → x < p ∧ y < q) ∧
    ∀ x y : ℝ, gain u v w j k x y < h

/-- Squared norm and real dot product in finite coordinates. -/
noncomputable def dot {ι : Type} [Fintype ι] (x y : ι → ℝ) : ℝ := ∑ i, x i * y i

noncomputable def applyBlock {ι κ : Type} [Fintype ι] (M : κ → ι → ℝ)
    (x : ι → ℝ) : κ → ℝ := fun i => ∑ j, M i j * x j

/-- The unweighted five-cycle gap. -/
noncomputable def pentagonGap : ℝ := (5 - Real.sqrt 5) / 2

/-- Squared Euclidean norm of a five-vector. -/
noncomputable def pentagonMass (x : Fin 5 → ℝ) : ℝ := ∑ i, (x i)^2

/-- The weight at i belongs to the edge from i to i+1, with cyclic indexing. -/
noncomputable def pentagonEnergy (w x : Fin 5 → ℝ) : ℝ :=
  ∑ i, w i * (x i - x (i+1))^2

/-- A comparison lower bound via the shifted determinant. -/
theorem lower (a b c s : ℝ) (ha : 0 < a-s) (hd : 0 ≤ (a-s)*(c-s)-b^2) (x y : ℝ) :
    s*(x^2+y^2) ≤ quad a b c x y := by
  apply le_of_mul_le_mul_left _ ha
  unfold quad
  linarith only [sq_nonneg ((a-s)*x - b*y), mul_nonneg hd (sq_nonneg y)]

/-- The least Rayleigh value comes with a nonzero eigenvector. -/
theorem least_mode (a b c : ℝ) (hb : 0 < b) :
    let s := least a b c
    (∀ x y, s*(x^2+y^2) ≤ quad a b c x y) ∧
    ∃ x y : ℝ, 0 < x^2+y^2 ∧ a*x-b*y = s*x ∧ c*y-b*x = s*y ∧
      quad a b c x y = s*(x^2+y^2) := by
  intro s
  have hr := Real.sq_sqrt (show 0 ≤ (a-c)^2 + 4*b^2 by positivity)
  have hx : c-a < Real.sqrt ((a-c)^2 + 4*b^2) := by
    by_contra! h
    have ht := Real.sqrt_nonneg ((a-c)^2 + 4*b^2)
    nlinarith only [hr, sq_pos_of_pos hb, mul_nonneg (sub_nonneg.mpr h)
      (show 0 ≤ c-a+Real.sqrt ((a-c)^2 + 4*b^2) by linarith)]
  have ha : 0 < a-s := by unfold s least; linarith only [hx]
  have hd : (a-s)*(c-s)-b^2 = 0 := by
    unfold s least
    linear_combination hr/4
  refine ⟨lower a b c s ha hd.ge, b, a-s, by positivity, by ring, ?_, ?_⟩
  · linarith only [hd]
  · unfold quad
    linear_combination (a-s)*hd

private theorem corner (a b c d : ℝ) (hd : 0 ≤ d) :
    box a b c d (a-d) (b+d) (c-d) := by
  simp [box, abs_of_nonneg hd]

private theorem lower_box (a b c d u v w : ℝ) (hb : 0 ≤ b)
    (h : box a b c d u v w) (x y : ℝ) :
    quad (a-d) (b+d) (c-d) |x| |y| ≤ quad u v w x y := by
  obtain ⟨h1,h2,h3⟩ := h
  have hu : a-d ≤ u := by linarith only [(abs_le.mp h1).1]
  have hw : c-d ≤ w := by linarith only [(abs_le.mp h3).1]
  have hv : |v| ≤ b+d := by
    rw [abs_le]
    constructor <;> linarith only [hb, (abs_le.mp h2).1, (abs_le.mp h2).2]
  have ht := le_abs_self (v*x*y)
  rw [abs_mul, abs_mul] at ht
  unfold quad
  rw [sq_abs, sq_abs]
  linarith only [mul_le_mul_of_nonneg_right hu (sq_nonneg x),
    mul_le_mul_of_nonneg_right hw (sq_nonneg y), ht,
    mul_le_mul_of_nonneg_right hv (mul_nonneg (abs_nonneg x) (abs_nonneg y))]

/-- Sharp entrywise robustness of a prescribed spectral floor. The witness
(c−s+b, a−s+b) works even beyond the first singular perturbation. -/
theorem entrywise_radius (a b c s d : ℝ) (ha : s < a) (hc : s < c)
    (hb : 0 ≤ b) (hd : 0 ≤ d) :
    safe a b c s d ↔ d * (a+c-2*s+2*b) ≤ (a-s)*(c-s)-b^2 := by
  have ht : 0 < a+c-2*s+2*b := by linarith
  constructor
  · intro H
    have hw := H _ _ _ (corner a b c d hd) (c-s+b) (a-s+b)
    apply le_of_mul_le_mul_left _ ht
    unfold quad at hw
    linarith only [hw]
  · intro h u v w H x y
    have h1 : 0 < a-d-s := by
      apply pos_of_mul_pos_left _ ht.le
      nlinarith only [h, sq_pos_of_pos (show 0 < a-s+b by linarith)]
    have h2 : 0 ≤ (a-d-s)*(c-d-s)-(b+d)^2 := by linarith only [h]
    have L := lower (a-d) (b+d) (c-d) s h1 h2 |x| |y|
    rw [sq_abs, sq_abs] at L
    exact L.trans (lower_box a b c d u v w hb H x y)

/-- Order-preserving inversion of the two comparison inequalities. -/
theorem displacement (a b c j k x y : ℝ) (ha : 0 < a) (hb : 0 ≤ b) (hc : 0 < c)
    (hd : 0 < det a b c) (hx : a*x-b*y ≤ j) (hy : c*y-b*x ≤ k) :
    x ≤ dx a b c j k ∧ y ≤ dy a b c j k := by
  unfold dx dy
  rw [le_div_iff₀ hd, le_div_iff₀ hd]
  unfold det
  exact ⟨by linarith only [mul_le_mul_of_nonneg_left hx hc.le, mul_le_mul_of_nonneg_left hy hb],
    by linarith only [mul_le_mul_of_nonneg_left hx hb, mul_le_mul_of_nonneg_left hy ha.le]⟩

private theorem solves (a b c j k : ℝ) (hd : 0 < det a b c) :
    a * dx a b c j k - b * dy a b c j k = j ∧
    c * dy a b c j k - b * dx a b c j k = k := by
  have h := hd.ne'
  unfold dx dy
  constructor <;> field_simp <;> unfold det <;> ring

/-- Completing the square, with the exact maximizing vector. -/
theorem energy (a b c j k : ℝ) (ha : 0 < a) (hd : 0 < det a b c) :
    (∀ x y, gain a b c j k x y ≤ budget a b c j k) ∧
    gain a b c j k (dx a b c j k) (dy a b c j k) = budget a b c j k := by
  let X := dx a b c j k
  let Y := dy a b c j k
  have h : 0 < det a b c := hd
  obtain ⟨hx,hy⟩ := solves a b c j k hd
  change a*X-b*Y = j at hx
  change c*Y-b*X = k at hy
  have hv : budget a b c j k = (j*X+k*Y)/2 := by
    unfold X Y dx dy budget
    field_simp
    ring
  have he (x y : ℝ) :
      budget a b c j k - gain a b c j k x y = quad a b c (x-X) (y-Y) / 2 := by
    rw [hv]
    unfold gain quad
    linear_combination (x-X/2)*hx + (y-Y/2)*hy
  constructor
  · intro x y
    apply sub_nonneg.mp
    rw [he]
    have hq := lower a b c 0 (by simpa) (by simpa [det] using hd.le) (x-X) (y-Y)
    rw [zero_mul] at hq
    exact div_nonneg hq (by norm_num)
  · exact (sub_eq_zero.mp (by simpa [quad] using he X Y :
      budget a b c j k - gain a b c j k X Y = 0)).symm

/-- Three strict bounds for an entire uncertainty box reduce to testing one
corner. Only the displacement variables are restricted to be nonnegative. -/
theorem one_corner (a b c j k p q h d : ℝ) (hb : 0 ≤ b) (hj : 0 ≤ j) (hk : 0 ≤ k)
    (hr : 0 ≤ d) (ha : 0 < a-d) (hc : 0 < c-d) (hd : 0 < det (a-d) (b+d) (c-d)) :
    limits a b c j k p q h d ↔
      dx (a-d) (b+d) (c-d) j k < p ∧ dy (a-d) (b+d) (c-d) j k < q ∧
      budget (a-d) (b+d) (c-d) j k < h := by
  have hB := add_nonneg hb hr
  have he := energy (a-d) (b+d) (c-d) j k ha hd
  constructor
  · intro H
    obtain ⟨h1,h2⟩ := H _ _ _ (corner a b c d hr)
    obtain ⟨hx,hy⟩ := solves (a-d) (b+d) (c-d) j k hd
    have hp := h1 _ _ (by unfold dx; positivity) (by unfold dy; positivity) hx.le hy.le
    exact ⟨hp.1,hp.2,he.2 ▸ h2 _ _⟩
  · rintro ⟨h1,h2,h3⟩ u v w H
    have hu : a-d ≤ u := by linarith only [(abs_le.mp H.1).1]
    have hv : v ≤ b+d := by linarith only [(abs_le.mp H.2.1).2]
    have hw : c-d ≤ w := by linarith only [(abs_le.mp H.2.2).1]
    constructor
    · intro x y hx hy hx' hy'
      have hxy := displacement (a-d) (b+d) (c-d) j k x y ha hB hc hd
        ((sub_le_sub (mul_le_mul_of_nonneg_right hu hx) (mul_le_mul_of_nonneg_right hv hy)).trans hx')
        ((sub_le_sub (mul_le_mul_of_nonneg_right hw hy) (mul_le_mul_of_nonneg_right hv hx)).trans hy')
      exact ⟨hxy.1.trans_lt h1, hxy.2.trans_lt h2⟩
    · intro x y
      apply lt_of_le_of_lt _ ((he.1 |x| |y|).trans_lt h3)
      unfold gain
      linarith only [lower_box a b c d u v w hb H x y, mul_le_mul_of_nonneg_left (le_abs_self x) hj,
        mul_le_mul_of_nonneg_left (le_abs_self y) hk]

/-- All three strict guarantees throughout the box are equivalent to five
affine tests on d. No smallness assumption on d or a priori definiteness
of the perturbed matrix is necessary. -/
theorem five_tests (a b c j k p q h d : ℝ) (hb : 0 ≤ b) (hj : 0 ≤ j) (hk : 0 ≤ k)
    (hp : 0 < p) (hq : 0 < q) (hr : 0 ≤ d) :
    let D := det a b c - d*(a+c+2*b)
    limits a b c j k p q h d ↔
      0 < a-d ∧ 0 < D ∧ c*j+b*k+d*(k-j) < p*D ∧
      b*j+a*k+d*(j-k) < q*D ∧
      c*j^2+2*b*j*k+a*k^2-d*(j-k)^2 < 2*h*D := by
  intro D
  have hB := add_nonneg hb hr
  have hexp : det (a-d) (b+d) (c-d) = D := by unfold D det; ring
  have necessary : limits a b c j k p q h d → 0 < a-d ∧ 0 < D := by
    intro H
    have h1 := (H _ _ _ (corner a b c d hr)).1
    have hA : 0 < a-d := by
      by_contra! hh
      have hc := h1 p 0 hp.le le_rfl
        (by linarith only [mul_nonpos_of_nonpos_of_nonneg hh hp.le, hj])
        (by linarith only [mul_nonneg hB hp.le, hk])
      exact (lt_irrefl p) hc.1
    refine ⟨hA, ?_⟩
    rw [← hexp]
    by_contra! bad
    have bx : (a-d)*((b+d)*q/(a-d)) = (b+d)*q := by field_simp
    have by' : (c-d)*q-(b+d)*((b+d)*q/(a-d)) ≤ 0 := by
      apply le_of_mul_le_mul_left _ hA
      unfold det at bad
      linarith only [mul_le_mul_of_nonneg_right bad hq.le, congrArg (fun t : ℝ => (b+d)*t) bx]
    have impossible := h1 ((b+d)*q/(a-d)) q (by positivity) hq.le
      (by rw [bx, sub_self]; exact hj) (by'.trans hk)
    exact (lt_irrefl q) impossible.2
  have equiv (ha : 0 < a-d) (hD : 0 < D) :
      limits a b c j k p q h d ↔
      c*j+b*k+d*(k-j) < p*D ∧ b*j+a*k+d*(j-k) < q*D ∧
      c*j^2+2*b*j*k+a*k^2-d*(j-k)^2 < 2*h*D := by
    have hdet : 0 < det (a-d) (b+d) (c-d) := by rwa [hexp]
    have hc : 0 < c-d := by
      apply pos_of_mul_pos_right _ ha.le
      unfold det at hdet
      linarith only [hdet, sq_nonneg (b+d)]
    rw [one_corner a b c j k p q h d hb hj hk hr ha hc hdet]
    unfold dx dy budget
    rw [hexp, div_lt_iff₀ hD, div_lt_iff₀ hD, div_lt_iff₀ (by positivity : 0 < 2*D)]
    ring_nf
  constructor
  · intro H
    obtain ⟨ha,hD⟩ := necessary H
    exact ⟨ha,hD,(equiv ha hD).mp H⟩
  · rintro ⟨ha,hD,H⟩
    exact (equiv ha hD).mpr H

/-- Eliminate a negative block P, allowing an imperfect solve. A residual r
costs at most its squared norm divided by the curvature bound m. -/
theorem elimination {ι κ : Type} [Fintype ι] [Fintype κ]
    (A : ι → ι → ℝ) (B : κ → ι → ℝ) (P : κ → κ → ℝ)
    (s m : ℝ) (hm : 0 < m)
    (ha : ∀ x, s*dot x x ≤ dot x (applyBlock A x))
    (hp : ∀ z, dot z (applyBlock P z) ≤ -m*dot z z)
    (x : ι → ℝ) (z r : κ → ℝ)
    (hr : ∀ i, r i = applyBlock B x i + applyBlock P z i) :
    s*dot x x - dot r r / m ≤
      dot x (applyBlock A x) + 2*dot z (applyBlock B x) + dot z (applyBlock P z) := by
  have he : dot z r = dot z (applyBlock B x) + dot z (applyBlock P z) := by
    simp only [dot, hr, mul_add, Finset.sum_add_distrib]
  have hh : 0 ≤ m^2*dot z z + 2*m*dot z r + dot r r := by
    have eq : m^2*dot z z + 2*m*dot z r + dot r r = ∑ i, (m*z i + r i)^2 := by
      simp only [dot, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl ?_
      intro i _
      ring
    rw [eq]
    exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hq : 0 ≤ m*dot z z + 2*dot z r + dot r r / m := by
    apply le_of_mul_le_mul_left _ hm
    rw [mul_zero, mul_add, mul_div_cancel₀ _ hm.ne']
    linarith only [hh]
  linarith only [hq, he, ha x, hp z]

/-- With the constraint solved exactly, negative semidefiniteness suffices.
This finite-dimensional identity underlies the sign in (5.28). -/
theorem exact_elimination {ι κ : Type} [Fintype ι] [Fintype κ]
    (A : ι → ι → ℝ) (B : κ → ι → ℝ) (P : κ → κ → ℝ)
    (hp : ∀ z, dot z (applyBlock P z) ≤ 0) (x : ι → ℝ) (z : κ → ℝ)
    (hz : ∀ i, applyBlock B x i + applyBlock P z i = 0) :
    dot x (applyBlock A x) ≤
      dot x (applyBlock A x) + 2*dot z (applyBlock B x) + dot z (applyBlock P z) := by
  have he : dot z (applyBlock B x) + dot z (applyBlock P z) = 0 := by
    simp only [dot, ← Finset.sum_add_distrib, ← mul_add, hz, mul_zero, Finset.sum_const_zero]
  linarith only [he, hp z]

/-- A spectral bracket for the comparison matrix of (5.25). -/
theorem paper_spectrum :
    det (979/1000) (52/1000) (315/1000) = 305681/1000000 ∧
    310952/1000000 < least (979/1000) (52/1000) (315/1000) ∧
    least (979/1000) (52/1000) (315/1000) < 310953/1000000 := by
  let t : ℝ := (979/1000-315/1000)^2 + 4*(52/1000)^2
  have ht : Real.sqrt t ^ 2 = t := Real.sq_sqrt (by unfold t; norm_num)
  have hp := Real.sqrt_nonneg t
  have hu : Real.sqrt t < 672096/1000000 := by
    by_contra! h
    have hh := mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 672096/1000000) h
    unfold t at *
    nlinarith only [ht, hh]
  have hl : 672094/1000000 < Real.sqrt t := by
    by_contra! h
    have hh := mul_self_le_mul_self hp h
    unfold t at *
    nlinarith only [ht, hh]
  unfold t at hu hl
  unfold least det
  exact ⟨by norm_num, by linarith only [hu], by linarith only [hl]⟩

/-- The rational response values and optimized quadratic energy in (5.27)
and (5.29), using the displayed matrix and force bounds as exact inputs. -/
theorem paper_values :
    dx (979/1000) (52/1000) (315/1000) (41/100000000) (236/10000000) =
      27127/6113620000 ∧
    dy (979/1000) (52/1000) (315/1000) (41/100000000) (236/10000000) =
      578143/7642025000 ∧
    budget (979/1000) (52/1000) (315/1000) (41/100000000) (236/10000000) =
      1092646191/1222724000000000000 := by
  norm_num [dx, dy, budget, det]

/-- The exact simultaneous entrywise tolerance for retaining a floor of 0.31.
At equality one shifted comparison matrix is singular. -/
theorem paper_floor_radius (d : ℝ) (hr : 0 ≤ d) :
    safe (979/1000) (52/1000) (315/1000) (31/100) d ↔ d ≤ 641/778000 := by
  rw [entrywise_radius _ _ _ _ d (by norm_num) (by norm_num) (by norm_num) hr]
  constructor <;> intro h <;> linarith only [h]

/-- Exact simultaneous tolerance for the three strict inequalities.
The force bounds are held fixed while the three matrix entries vary. -/
theorem paper_joint_radius (d : ℝ) (hr : 0 ≤ d) :
    limits (979/1000) (52/1000) (315/1000) (41/100000000) (236/10000000)
      (444/100000000) (757/10000000) (894/1000000000000) d ↔ d < 21841/734928000 := by
  have ht := five_tests (979/1000) (52/1000) (315/1000) (41/100000000) (236/10000000)
    (444/100000000) (757/10000000) (894/1000000000000) d
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hr
  dsimp only [det] at ht
  rw [ht]
  constructor
  · rintro ⟨_,_,hx,_,_⟩
    linarith only [hx]
  · intro h
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith only [h]

/-- The unperturbed comparison inequalities with the paper's strict bounds. -/
theorem paper_bounds :
    (∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
      (979/1000)*x - (52/1000)*y ≤ 41/100000000 →
      (315/1000)*y - (52/1000)*x ≤ 236/10000000 →
      x < 444/100000000 ∧ y < 757/10000000) ∧
    (∀ x y : ℝ, gain (979/1000) (52/1000) (315/1000) (41/100000000)
      (236/10000000) x y < 894/1000000000000) := by
  have h := (paper_joint_radius 0 le_rfl).mpr (by norm_num)
  exact h _ _ _ (by norm_num [box])

/-- The residual identity for the regular pentagon, adapted from Study 02.
The squared mean removes the constant mode. -/
private theorem pentagon_squares (x : Fin 5 → ℝ) (r : ℝ) (hr : r^2 = 5) :
    r * ((∑ i, (x i - x (i+1))^2) - ((5-r)/2) * pentagonMass x) + (∑ i, x i)^2 =
      ∑ i : Fin 5, (((r-1)/2)*x i - x (i+1) - x (i+4))^2 := by
  norm_num [pentagonMass, Fin.sum_univ_five]
  linear_combination (((x 0)^2 + (x 1)^2 + (x 2)^2 + (x 3)^2 + (x 4)^2) / 4) * hr

/-- A lower bound for the energy of a single weighted pentagon. -/
theorem pentagon_bound (w x : Fin 5 → ℝ) (u : ℝ)
    (hu : 0 ≤ u) (hw : ∀ i, u ≤ w i) (hx : (∑ i, x i) = 0) :
    (u * pentagonGap) * pentagonMass x ≤ pentagonEnergy w x := by
  have hbase : pentagonGap * pentagonMass x ≤ ∑ i, (x i - x (i+1))^2 := by
    have he := pentagon_squares x (Real.sqrt 5) (Real.sq_sqrt (by norm_num))
    rw [hx, zero_pow (by decide : 2 ≠ 0), add_zero] at he
    refine sub_nonneg.mp (nonneg_of_mul_nonneg_right ?_ (by positivity : 0 < Real.sqrt 5))
    unfold pentagonGap
    rw [he]
    exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left hbase hu).trans ?_
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (hw i) (sq_nonneg _))

/-- Coupled five-cycles on the two mean-zero subspaces. The interaction
can be any function satisfying the indicated bound on its magnitude. -/
theorem coupled_pentagons (w z : Fin 5 → ℝ) (u v b s : ℝ)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : ∀ i, u ≤ w i) (hz : ∀ i, v ≤ z i)
    (F : (Fin 5 → ℝ) → (Fin 5 → ℝ) → ℝ)
    (hF : ∀ x y, |F x y| ≤ b * Real.sqrt (pentagonMass x) * Real.sqrt (pentagonMass y))
    (ha : 0 < u * pentagonGap - s)
    (hd : 0 ≤ (u * pentagonGap - s) * (v * pentagonGap - s) - b^2)
    (x y : Fin 5 → ℝ) (hx : (∑ i, x i) = 0) (hy : (∑ i, y i) = 0) :
    s * (pentagonMass x + pentagonMass y) ≤
      pentagonEnergy w x + pentagonEnergy z y - 2 * F x y := by
  have hmx : 0 ≤ pentagonMass x := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hmy : 0 ≤ pentagonMass y := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have h := lower (u * pentagonGap) b (v * pentagonGap) s ha hd
    (Real.sqrt (pentagonMass x)) (Real.sqrt (pentagonMass y))
  unfold quad at h
  rw [Real.sq_sqrt hmx, Real.sq_sqrt hmy] at h
  linarith only [h, pentagon_bound w x u hu hw hx, pentagon_bound z y v hv hz hy,
    (le_abs_self (F x y)).trans (hF x y)]

/-- A first eigenmode of the regular pentagon with nonzero mass. -/
private theorem pentagon_mode :
    ∃ x : Fin 5 → ℝ, (∑ i, x i) = 0 ∧ 0 < pentagonMass x ∧
      ∀ i, 2*x i - x (i+1) - x (i+4) = pentagonGap * x i := by
  let t : ℝ := (Real.sqrt 5 - 1)/2
  have ht : t^2 + t = 1 := by
    unfold t
    linear_combination (1/4) * Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)
  let x : Fin 5 → ℝ := fun i =>
    if i = 0 then 0 else if i = 1 then 1 else if i = 2 then t else if i = 3 then -t else -1
  refine ⟨x, ?_, ?_, ?_⟩
  · norm_num [x, Fin.sum_univ_five]
  · norm_num [pentagonMass, x, Fin.sum_univ_five]
    linarith only [sq_nonneg t]
  · rw [show pentagonGap = 2 - t by unfold pentagonGap t; ring]
    intro i
    fin_cases i <;> norm_num [x] <;> linarith only [ht]

/-- For unit weights and the cross term -2 b ⟨x,y⟩, the optimal bound is
the unit pentagon gap minus b. Parallel copies of one mode attain it. -/
theorem coupled_unit_sharp (b : ℝ) (hb : 0 ≤ b) :
    (∀ x y : Fin 5 → ℝ, (∑ i, x i) = 0 → (∑ i, y i) = 0 →
      (pentagonGap-b) * (pentagonMass x + pentagonMass y) ≤
        pentagonEnergy (fun _ => 1) x + pentagonEnergy (fun _ => 1) y -
          2*b * (∑ i, x i * y i)) ∧
    ∃ x : Fin 5 → ℝ, (∑ i, x i) = 0 ∧ 0 < pentagonMass x ∧
      (∀ i, 2*x i - x (i+1) - x (i+4) - b*x i = (pentagonGap-b)*x i) ∧
      (pentagonGap-b) * (pentagonMass x + pentagonMass x) =
        pentagonEnergy (fun _ => 1) x + pentagonEnergy (fun _ => 1) x -
          2*b * (∑ i, x i * x i) := by
  constructor
  · intro x y hx hy
    have hxy : 2*(∑ i, x i * y i) ≤ pentagonMass x + pentagonMass y := by
      unfold pentagonMass
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum (fun i _ => by linarith only [sq_nonneg (x i - y i)])
    have h1 (z : Fin 5 → ℝ) (hz : (∑ i, z i) = 0) :=
      pentagon_bound (fun _ => 1) z 1 zero_le_one (fun _ => le_rfl) hz
    linarith only [h1 x hx, h1 y hy, mul_le_mul_of_nonneg_left hxy hb]
  · obtain ⟨x, hx, hp, hmode⟩ := pentagon_mode
    refine ⟨x, hx, hp, fun i => ?_, ?_⟩
    · linarith only [hmode i]
    have he := pentagon_squares x (Real.sqrt 5) (Real.sq_sqrt (by norm_num))
    have hz (i : Fin 5) : ((Real.sqrt 5 - 1)/2)*x i - x (i+1) - x (i+4) = 0 := by
      have hi := hmode i
      unfold pentagonGap at hi
      linarith only [hi]
    simp only [hx, hz, zero_pow (by decide : 2 ≠ 0), Finset.sum_const_zero, add_zero] at he
    have hvan := (mul_eq_zero.mp he).resolve_left (by positivity : Real.sqrt 5 ≠ 0)
    have heq : pentagonEnergy (fun _ => 1) x = pentagonGap * pentagonMass x := by
      simpa only [pentagonEnergy, pentagonGap, one_mul] using sub_eq_zero.mp hvan
    rw [heq]
    simp only [pentagonMass, ← sq]
    ring

/-- A sharp lower bound for all pairs of five-cycles with prescribed edge
floors. Constant weights at both floors attain the bound simultaneously. -/
theorem weighted_optimal (u v b : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) (hb : 0 < b) :
    let s := least (u * pentagonGap) b (v * pentagonGap)
    (∀ w z : Fin 5 → ℝ, (∀ i, u ≤ w i) → (∀ i, v ≤ z i) →
      ∀ x y : Fin 5 → ℝ, (∑ i, x i) = 0 → (∑ i, y i) = 0 →
        s * (pentagonMass x + pentagonMass y) ≤
          pentagonEnergy w x + pentagonEnergy z y - 2*b * (∑ i, x i * y i)) ∧
    ∃ x y : Fin 5 → ℝ, (∑ i, x i) = 0 ∧ (∑ i, y i) = 0 ∧
      0 < pentagonMass x + pentagonMass y ∧
      s * (pentagonMass x + pentagonMass y) =
        pentagonEnergy (fun _ => u) x + pentagonEnergy (fun _ => v) y -
          2*b * (∑ i, x i * y i) := by
  intro s
  obtain ⟨hl, p, q, hpq, _, _, he⟩ :=
    least_mode (u * pentagonGap) b (v * pentagonGap) hb
  constructor
  · intro w z hw hz x y hx hy
    have h : s * (pentagonMass x + pentagonMass y) ≤
        (u * pentagonGap) * pentagonMass x + (v * pentagonGap) * pentagonMass y -
          2*b * (∑ i, x i * y i) := by
      unfold pentagonMass
      rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum,
        Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum (fun i _ => ?_)
      have hi := hl (x i) (y i)
      unfold quad at hi
      unfold s
      linarith only [hi]
    exact h.trans (sub_le_sub (add_le_add (pentagon_bound w x u hu hw hx)
      (pentagon_bound z y v hv hz hy)) le_rfl)
  · obtain ⟨f, hf, hp, hmode⟩ := pentagon_mode
    have hres := pentagon_squares f (Real.sqrt 5) (Real.sq_sqrt (by norm_num))
    have hz (i : Fin 5) : ((Real.sqrt 5 - 1)/2)*f i - f (i+1) - f (i+4) = 0 := by
      have hi := hmode i
      unfold pentagonGap at hi
      linarith only [hi]
    simp only [hf, hz, zero_pow (by decide : 2 ≠ 0), Finset.sum_const_zero, add_zero] at hres
    have hsum : (∑ i, (f i - f (i+1))^2) = pentagonGap * pentagonMass f :=
      sub_eq_zero.mp ((mul_eq_zero.mp hres).resolve_left (by positivity : Real.sqrt 5 ≠ 0))
    let g : ℝ → Fin 5 → ℝ := fun t i => t * f i
    have hmean (t : ℝ) : (∑ i, g t i) = 0 := by
      dsimp only [g]
      rw [← Finset.mul_sum, hf, mul_zero]
    have hmass (t : ℝ) : pentagonMass (g t) = t^2 * pentagonMass f := by
      simp only [pentagonMass, g, mul_pow, Finset.mul_sum]
    have henergy (t a : ℝ) : pentagonEnergy (fun _ => a) (g t) =
        a * t^2 * (pentagonGap * pentagonMass f) := by
      rw [← hsum]
      simp only [pentagonEnergy, g, ← mul_sub, mul_pow, mul_assoc, Finset.mul_sum]
    have hprod : (∑ i, g p i * g q i) = p*q * pentagonMass f := by
      rw [pentagonMass, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      dsimp only [g]
      ring
    refine ⟨g p, g q, hmean p, hmean q, ?_, ?_⟩
    · rw [hmass, hmass, ← add_mul]
      exact mul_pos hpq hp
    · rw [hmass, hmass, henergy, henergy, hprod]
      unfold quad at he
      unfold s
      linear_combination -(pentagonMass f) * he

end Coupled

#print axioms Coupled.least_mode
#print axioms Coupled.entrywise_radius
#print axioms Coupled.displacement
#print axioms Coupled.energy
#print axioms Coupled.five_tests
#print axioms Coupled.elimination
#print axioms Coupled.exact_elimination
#print axioms Coupled.paper_spectrum
#print axioms Coupled.paper_values
#print axioms Coupled.paper_floor_radius
#print axioms Coupled.paper_joint_radius
#print axioms Coupled.paper_bounds
#print axioms Coupled.coupled_pentagons
#print axioms Coupled.coupled_unit_sharp
#print axioms Coupled.weighted_optimal
