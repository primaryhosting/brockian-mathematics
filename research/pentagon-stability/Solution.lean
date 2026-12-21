module
public import Mathlib

@[expose] public section
/-!
# Quantitative stability of the weighted pentagon

All sums are over the five vertices, with edge i running from i to i+1.
We state the estimates for every admissible Rayleigh lower bound.
-/
namespace Rigid

abbrev V := Fin 5

noncomputable def lambda5 : ℝ := 3 - Real.goldenRatio

def bilin (w : V → ℝ) (g : ℝ) (x y : V → ℝ) : ℝ :=
  (∑ i, w i * (x i - x (i+1)) * (y i - y (i+1))) - g * ∑ i, x i * y i

/-- A lower bound on the zero-mean subspace for the weighted Laplacian. -/
def Lower (w : V → ℝ) (g : ℝ) : Prop :=
  ∀ x : V → ℝ, (∑ i, x i) = 0 → 0 ≤ bilin w g x x

/-- Weights in cyclic order, with slopes 2, φ−1, −φ, −φ, φ−1. -/
noncomputable def perturb (t : ℝ) (i : V) : ℝ :=
  1 + t * (if i.val = 0 then 2
           else if i.val = 1 ∨ i.val = 4 then Real.goldenRatio - 1
           else -Real.goldenRatio)

noncomputable def probe (j i : V) : ℝ := (if i = j then 1 else 0) - 1/5


/-- Weighted Cauchy–Schwarz on the zero-mean subspace.
The discriminant argument also covers a degenerate form. -/
theorem cs (w : V → ℝ) (g : ℝ) (hg : Lower w g) (x y : V → ℝ)
    (hx : ∑ i, x i = 0) (hy : ∑ i, y i = 0) :
    (bilin w g x y)^2 ≤ bilin w g x x * bilin w g y y := by
  have hpoly : ∀ t : ℝ,
      0 ≤ bilin w g x x * (t*t) + (2 * bilin w g x y) * t + bilin w g y y := by
    intro t
    have hz : (∑ i, (t * x i + y i)) = 0 := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, hx, hy, mul_zero, add_zero]
    have h := hg (fun i => t * x i + y i) hz
    convert h using 1
    simp only [bilin, Fin.sum_univ_succ]
    ring
  have hd := discrim_le_zero hpoly
  unfold discrim at hd
  linarith

/-- The centered indicator of a vertex is an admissible test vector. -/
theorem probe_sum (j : V) : ∑ i, probe j i = 0 := by
  unfold probe
  rw [Finset.sum_sub_distrib]
  norm_num [V]

/-- Each difference of the centered indicator has magnitude at most one. -/
theorem probe_energy (w : V → ℝ) (g : ℝ) (hw : ∀ i, 0 ≤ w i)
    (hs : ∑ i, w i = 5) (h0 : 0 ≤ g) (j : V) :
    bilin w g (probe j) (probe j) ≤ 5 := by
  unfold bilin
  refine le_trans (sub_le_self _ (mul_nonneg h0
    (Finset.sum_nonneg (fun i _ => mul_self_nonneg _)))) ?_
  rw [← hs]
  refine Finset.sum_le_sum (fun i _ => ?_)
  have hsq : (probe j i - probe j (i+1)) * (probe j i - probe j (i+1)) ≤ 1 := by
    unfold probe
    split <;> split <;> norm_num
  rw [mul_assoc]
  exact mul_le_of_le_one_right (hw i) hsq

/-- Pairing with a centered indicator extracts exactly the local residual. -/
theorem probe_mixed (w : V → ℝ) (g : ℝ) (x : V → ℝ) (hx : ∑ i, x i = 0) (j : V) :
    bilin w g x (probe j) =
      w j * (x j - x (j+1)) + w (j-1) * (x j - x (j-1)) - g * x j := by
  have hsum : (∑ i, x i * probe j i) = x j := by
    simp only [probe, mul_sub, mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib]
    rw [← Finset.sum_mul, hx]
    simp
  unfold bilin
  rw [hsum]
  have hstep (i : V) : i+1 = j ↔ i = j-1 := eq_sub_iff_add_eq.symm
  have hp (i : V) : probe j i - probe j (i+1) =
      (if i=j then 1 else 0) - (if i=j-1 then 1 else 0) := by
    unfold probe
    simp only [hstep]
    ring
  simp only [hp, mul_sub _ (ite _ _ _), mul_ite, mul_one, mul_zero,
    Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, sub_add_cancel]
  ring

/-- The squared residual at any vertex is bounded by five times the excess energy. -/
theorem probe_bound (w : V → ℝ) (g : ℝ) (hw : ∀ i, 0 ≤ w i)
    (hs : ∑ i, w i = 5) (hg : Lower w g) (h0 : 0 ≤ g) (x : V → ℝ)
    (hx : ∑ i, x i = 0) (j : V) :
    (w j * (x j - x (j+1)) + w (j-1) * (x j - x (j-1)) - g * x j)^2 ≤
      bilin w g x x * 5 := by
  rw [← probe_mixed w g x hx j]
  exact (cs w g hg x _ hx (probe_sum j)).trans
    (mul_le_mul_of_nonneg_left (probe_energy w g hw hs h0 j) (hg x hx))



/-- Height of the plateau, the reciprocal of the uniform spectral gap. -/
noncomputable def peak : ℝ := (Real.goldenRatio + 2) / 5

/-- A zero-mean first harmonic with unit drop to the right of vertex 0. -/
noncomputable def shape : V → ℝ := ![peak, peak - 1, 2-4*peak, peak - 1, peak]

noncomputable def plateau (j i : V) : ℝ := shape (i-j)

theorem plateau_zero (j : V) : (∑ i, plateau j i) = 0 := by
  have hz : (∑ i, shape i) = 0 := by
    norm_num [V, shape, Fin.sum_univ_succ]
    ring
  exact ((Equiv.subRight j).sum_comp shape).trans hz

theorem plateau_norm (j : V) : (∑ i, plateau j i * plateau j i) = 2 := by
  have hn : (∑ i, shape i * shape i) = 2 := by
    norm_num [V, shape, Fin.sum_univ_succ]
    unfold peak
    linear_combination (4/5) * Real.goldenRatio_sq
  exact ((Equiv.subRight j).sum_comp (fun i => shape i * shape i)).trans hn

/-- Every edge carries the same total squared drop over the five rotations. -/
theorem plateau_edge (i : V) :
    (∑ j, (plateau j i - plateau j (i+1))^2) = 2 * lambda5 := by
  have he : (∑ k, (shape k - shape (k+1))^2) = 2 * lambda5 := by
    norm_num [V, shape, Fin.sum_univ_succ]
    unfold peak lambda5
    linear_combination 2 * Real.goldenRatio_sq
  simp only [plateau, show ∀ j : V, i + 1 - j = i - j + 1 from fun j => by abel]
  exact ((Equiv.subLeft i).sum_comp (fun k => (shape k - shape (k+1))^2)).trans he

/-- Summing the residual energies removes the locations of the weights. -/
theorem plateau_total (w : V → ℝ) (g : ℝ) (hs : ∑ i, w i = 5) :
    (∑ j, bilin w g (plateau j) (plateau j)) = 10 * (lambda5 - g) := by
  simp only [bilin, plateau_norm, Finset.sum_sub_distrib]
  simp only [mul_assoc, ← sq]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, plateau_edge, ← Finset.sum_mul, hs, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, show Fintype.card V = 5 by decide]
  norm_num
  ring

/-- Square error about a constant splits into variance and squared bias. -/
theorem variance_split (w : V → ℝ) (hs : ∑ i, w i = 5) (b : ℝ) :
    (∑ i, (w i - b)^2) = (∑ i, (w i - 1)^2) + 5 * (1 - b)^2 := by
  have h (i : V) : (w i - b)^2 = (w i - 1)^2 + (2*(1-b)*w i + (b^2 - 1)) := by ring
  simp only [h, Finset.sum_add_distrib, ← Finset.mul_sum, hs, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, show Fintype.card V = 5 by decide]
  norm_num
  ring

/-- Stability for a normalized weighted pentagon. The rotation centered at
j isolates w j in the bilinear pairing with the j-th probe. -/
theorem stability (w : V → ℝ) (g : ℝ) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 5)
    (hg : Lower w g) (h0 : 0 ≤ g) :
    (∑ i, (w i - 1)^2) + 5 * (1 - g * ((Real.goldenRatio+2)/5))^2 ≤ 50 * (lambda5 - g) := by
  have local_bound (j : V) :
      (w j - g * peak)^2 ≤ bilin w g (plateau j) (plateau j) * 5 := by
    have hb := probe_bound w g hw hs hg h0 (plateau j) (plateau_zero j) j
    have hA : plateau j j = peak := by unfold plateau; rw [sub_self]; rfl
    have hB : plateau j (j+1) = peak-1 := by unfold plateau; rw [add_sub_cancel_left]; rfl
    have hC : plateau j (j-1) = peak := by
      unfold plateau
      rw [show j - 1 - j = -(1 : V) by abel]
      rfl
    rw [hA, hB, hC, sub_self, mul_zero, add_zero, sub_sub_cancel, mul_one] at hb
    exact hb
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun j _ => local_bound j)
  rw [variance_split w hs, ← Finset.sum_mul, plateau_total w g hs] at hsum
  change (∑ i, (w i - 1)^2) + 5 * (1 - g * peak)^2 ≤ _
  linarith



-- The two golden-ratio modes together have constant weighted energy per edge.
private noncomputable def firstMode : V → ℝ :=
  ![2, Real.goldenRatio-1, -Real.goldenRatio, -Real.goldenRatio, Real.goldenRatio-1]

private noncomputable def secondMode : V → ℝ :=
  ![0, 1, Real.goldenRatio-1, 1-Real.goldenRatio, -1]

set_option maxHeartbeats 1000000 in
private theorem gap_identity (w : V → ℝ) (g : ℝ) :
    bilin w g firstMode firstMode + (2 + Real.goldenRatio) * bilin w g secondMode secondMode =
      4 * lambda5 * (∑ i, w i) - 20 * g := by
  norm_num [bilin, V, firstMode, secondMode, lambda5, Fin.sum_univ_five]
  linear_combination
    (w 0 + (Real.goldenRatio + 3) * (w 1 + w 3) + (4 * Real.goldenRatio + 4) * w 2 +
      w 4 - (2 * Real.goldenRatio + 6) * g) * Real.goldenRatio_sq

/-- Under total edge weight five, no valid lower bound exceeds the uniform gap. -/
theorem gap_le (w : V → ℝ) (g : ℝ) (h : ∑ i, w i = 5) (hg : Lower w g) :
    g ≤ lambda5 := by
  have hu := hg firstMode (by norm_num [firstMode, V, Fin.sum_univ_five]; ring)
  have hv := hg secondMode (by norm_num [secondMode, V, Fin.sum_univ_five])
  have hpos : 0 ≤ 2 + Real.goldenRatio := by linarith [Real.goldenRatio_pos]
  have hb := add_nonneg hu (mul_nonneg hpos hv)
  rw [gap_identity, h] at hb
  linarith

-- The coefficient of the energy excess is the gap between the two
-- positive eigenvalues. The mean term vanishes on the test subspace.
set_option maxHeartbeats 1000000 in
private theorem uniform_squares (x : V → ℝ) :
    (2 * Real.goldenRatio - 1) * bilin (fun _ => 1) lambda5 x x + (∑ i, x i)^2 =
      ∑ i : V, ((Real.goldenRatio - 1)*x i - x (i+1) - x (i+4))^2 := by
  norm_num [bilin, V, lambda5, Fin.sum_univ_five]
  linear_combination ((x 0)^2 + (x 1)^2 + (x 2)^2 + (x 3)^2 + (x 4)^2) * Real.goldenRatio_sq

/-- For the uniform pentagon, lambda5 bounds the Rayleigh quotient from below. -/
theorem uniform : Lower (fun _ => 1) lambda5 := by
  intro x hx
  have hpos : 0 < 2 * Real.goldenRatio - 1 := by linarith [Real.one_lt_goldenRatio]
  have he := uniform_squares x
  rw [hx, zero_pow (by decide : 2 ≠ 0), add_zero] at he
  apply nonneg_of_mul_nonneg_right _ hpos
  rw [he]
  exact Finset.sum_nonneg (fun i _ => sq_nonneg _)



/-- The two squared drops adjacent to the plateau are 1 and the next two
are 2 − φ. This determines the weighted energy of every rotation. -/
theorem plateau_at (w : V → ℝ) (g : ℝ) (j : V) :
    bilin w g (plateau j) (plateau j) =
      w j + w (j+3) + (2-Real.goldenRatio)*(w (j+1)+w (j+2)) - 2*g := by
  unfold bilin
  rw [plateau_norm, ← Equiv.sum_comp (Equiv.addRight j)
    (fun i => w i * (plateau j i - plateau j (i + 1)) * (plateau j i - plateau j (i + 1)))]
  have he (i : V) :
      plateau j ((Equiv.addRight j) i) - plateau j ((Equiv.addRight j) i + 1) =
        shape i - shape (i+1) := by
    change shape (i+j-j) - shape (i+j+1-j) = _
    rw [add_sub_cancel_right, show i+j+1-j = i+1 by abel]
  simp only [he]
  norm_num [V, Fin.sum_univ_five, shape, add_comm _ j]
  unfold peak
  linear_combination (w (j+1)+w (j+2)) * Real.goldenRatio_sq

theorem centered_at (w : V → ℝ) (g : ℝ) (j : V) :
    bilin w g (probe j) (probe j) = w j + w (j-1) - (4/5)*g := by
  rw [probe_mixed w g _ (probe_sum j) j]
  have hp : j+1 ≠ j := by fin_cases j <;> decide
  have hm : j-1 ≠ j := by intro h; exact one_ne_zero (sub_eq_self.mp h)
  simp only [probe, ite_true, ite_eq_right hp, ite_eq_right hm]
  ring

set_option maxHeartbeats 3000000 in
theorem rotation_identity (w : V → ℝ) (g : ℝ) (hs : ∑ i, w i = 5) :
    (∑ j, bilin w g (plateau j) (plateau j) * bilin w g (probe j) (probe j)) +
      (Real.goldenRatio-3/2) * bilin (fun _ => 1) lambda5 (fun i => w i-1) (fun i => w i-1) =
      (20-8*g)*(lambda5-g) := by
  simp only [plateau_at, centered_at]
  suffices h : (∑ j, (w j + w (j+3) + (2-Real.goldenRatio)*(w (j+1)+w (j+2)) - 2*g) *
      (w j + w (j-1) - (4/5)*g)) +
      (Real.goldenRatio-3/2) * bilin (fun _ => 1) lambda5 (fun i => w i-1) (fun i => w i-1) =
      (20-8*g)*(lambda5-g) +
        ((∑ i, w i)-5)*((7-3*Real.goldenRatio)/2*((∑ i, w i)+5)+
        (7*Real.goldenRatio-11)-(4+8*lambda5/5)*g) by
    rw [h, hs, sub_self, zero_mul, add_zero]
  norm_num [V, Fin.sum_univ_five, bilin, lambda5]
  simp only [show (-1 : Fin 5) = 4 by decide]
  linear_combination ((w 0 - 1)^2 + (w 1 - 1)^2 + (w 2 - 1)^2 + (w 3 - 1)^2 +
    (w 4 - 1)^2) * Real.goldenRatio_sq

/-- Using the exact energy of each probe retains cancellation between
rotations, replacing the constant 50 by 20 − 8g. -/
theorem stability_refined (w : V → ℝ) (g : ℝ) (hs : ∑ i, w i = 5)
    (hg : Lower w g) :
    (∑ i, (w i - 1)^2) + 5 * (1 - g * ((Real.goldenRatio+2)/5))^2 ≤ (20-8*g) * (lambda5 - g) := by
  have local_bound (j : V) :
      (w j - g * peak)^2 ≤ bilin w g (plateau j) (plateau j) * bilin w g (probe j) (probe j) := by
    have hb := cs w g hg (plateau j) (probe j) (plateau_zero j) (probe_sum j)
    rw [probe_mixed _ _ _ (plateau_zero j)] at hb
    have hA : plateau j j = peak := by unfold plateau; rw [sub_self]; rfl
    have hB : plateau j (j+1) = peak-1 := by unfold plateau; rw [add_sub_cancel_left]; rfl
    have hC : plateau j (j-1) = peak := by
      unfold plateau
      rw [show j - 1 - j = -(1 : V) by abel]
      rfl
    rw [hA, hB, hC, sub_self, mul_zero, add_zero, sub_sub_cancel, mul_one] at hb
    exact hb
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun j _ => local_bound j)
  rw [variance_split w hs] at hsum
  have hz : (∑ i, (w i - 1)) = 0 := by rw [Finset.sum_sub_distrib, hs]; norm_num [V]
  have hu := uniform (fun i => w i - 1) hz
  have hc : 0 ≤ Real.goldenRatio - 3/2 := by
    unfold Real.goldenRatio
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num), Real.sqrt_nonneg 5]
  rw [← rotation_identity _ _ hs]
  exact hsum.trans (le_add_of_nonneg_right (mul_nonneg hc hu))



private theorem perturb_vec (t : ℝ) (i : V) : perturb t i =
      1 + t * (![2, Real.goldenRatio-1, -Real.goldenRatio, -Real.goldenRatio,
        Real.goldenRatio-1] : V → ℝ) i := by
  fin_cases i <;> rfl

private noncomputable def residue (x : V → ℝ) (i : V) : ℝ :=
  (Real.goldenRatio-1) * x i - x (i+1) - x (i+4)

-- An explicit factor through the residual of the uniform gap inequality.
private noncomputable def partner (x : V → ℝ) : V → ℝ :=
  ![2*x 0, 2*x 1, lambda5 * (x 3-x 1) - Real.goldenRatio*x 2,
    (2*Real.goldenRatio-4)*x 3, lambda5 * (x 3-x 0) - Real.goldenRatio*x 4]

set_option maxHeartbeats 1500000 in
private theorem perturb_identity (x : V → ℝ) (t : ℝ) :
    bilin (perturb t) (lambda5 - 10*t^2) x x =
      bilin (fun _ => 1) lambda5 x x +
        t * (∑ i, residue x i * partner x i) + 10*t^2 * ∑ i, (x i)^2 := by
  norm_num [bilin, perturb_vec, residue, partner, lambda5, V, Fin.sum_univ_five]
  linear_combination
    (t * (-(x 0)*(x 4) - (x 1)*(x 2) + (x 2)^2 + (x 2)*(x 3)
      - 2*(x 3)^2 + (x 3)*(x 4) + (x 4)^2)) * Real.goldenRatio_sq

private theorem phi_aux : 8 / 5 ≤ Real.goldenRatio := by
  have h : 0 < Real.goldenRatio + 3 / 5 := by linarith [Real.goldenRatio_pos]
  rw [← sub_nonneg]
  apply nonneg_of_mul_nonneg_right _ h
  nlinarith [Real.goldenRatio_sq]

private theorem partner_row (a b c : ℝ) :
    (lambda5 * (a - b) - Real.goldenRatio * c)^2 ≤ 6*a^2 + 6*b^2 + 9*c^2 := by
  have hl : lambda5^2 ≤ 2 := by
    unfold lambda5
    nlinarith [Real.goldenRatio_sq, phi_aux]
  have hp : Real.goldenRatio^2 ≤ 3 := by
    linarith [Real.goldenRatio_sq, Real.goldenRatio_lt_two]
  have bound (r s z : ℝ) : (r - s - z)^2 ≤ 3*r^2 + 3*s^2 + 3*z^2 := by
    nlinarith [sq_nonneg (r+s), sq_nonneg (r+z), sq_nonneg (s-z)]
  rw [mul_sub]
  apply (bound _ _ _).trans
  simp only [mul_pow]
  linarith only [mul_le_mul_of_nonneg_right hl (sq_nonneg a),
    mul_le_mul_of_nonneg_right hl (sq_nonneg b), mul_le_mul_of_nonneg_right hp (sq_nonneg c)]

private theorem partner_bound (x : V → ℝ) :
    ∑ i, (partner x i)^2 ≤ 13 * ∑ i, (x i)^2 := by
  have hd : (2 * Real.goldenRatio - 4)^2 ≤ 1 := by
    nlinarith [Real.goldenRatio_sq, phi_aux]
  have h3 : ((2 * Real.goldenRatio - 4) * x 3)^2 ≤ (x 3)^2 := by
    rw [mul_pow]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hd (sq_nonneg (x 3))
  norm_num [partner, V, Fin.sum_univ_five]
  linarith only [partner_row (x 3) (x 1) (x 2), partner_row (x 3) (x 0) (x 4), h3,
    sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2), sq_nonneg (x 4)]

private theorem residual_bound (x : V → ℝ) (hx : (∑ i, x i) = 0) :
    ∑ i, (residue x i)^2 ≤ 3 * bilin (fun _ => 1) lambda5 x x := by
  have he := uniform_squares x
  rw [hx, zero_pow (by decide : 2 ≠ 0), add_zero] at he
  unfold residue
  rw [← he]
  exact mul_le_mul_of_nonneg_right (by linarith [Real.goldenRatio_lt_two]) (uniform x hx)

private theorem young_sum (x : V → ℝ) (t : ℝ) :
    0 ≤ 4 * (∑ i, (residue x i)^2) + 12*t * (∑ i, residue x i * partner x i) +
      9*t^2 * ∑ i, (partner x i)^2 := by
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_nonneg
  intro i _
  convert sq_nonneg (2 * residue x i + 3*t*partner x i) using 1
  ring

/-- Along the explicit perturbation the optimal lower bound loses at most 10 t². -/
theorem perturb_lower (t : ℝ) : Lower (perturb t) (lambda5 - 10*t^2) := by
  intro x hx
  rw [perturb_identity]
  have he := mul_le_mul_of_nonneg_left (partner_bound x) (sq_nonneg t)
  have hn : 0 ≤ (∑ i, (x i)^2) := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  linarith only [residual_bound x hx, young_sum x t, he, mul_nonneg (sq_nonneg t) hn]


/-- The normalized pentagon reaches the uniform lower bound exactly at uniform weights. -/
theorem rigid (w : V → ℝ) (hs : ∑ i, w i = 5) :
    Lower w lambda5 ↔ ∀ i, w i = 1 := by
  constructor
  · intro hg i
    have h := stability_refined w lambda5 hs hg
    have hi : (w i - 1)^2 ≤ ∑ j, (w j - 1)^2 :=
      Finset.single_le_sum (f := fun j => (w j - 1)^2) (fun j _ => sq_nonneg _)
        (Finset.mem_univ i)
    have ht := sq_nonneg (1 - lambda5 * ((Real.goldenRatio+2)/5))
    apply sub_eq_zero.mp
    apply sq_eq_zero_iff.mp
    exact le_antisymm (by linarith only [hi, ht, h]) (sq_nonneg _)
  · intro h
    rw [show w = (fun _ => 1) from funext h]
    exact uniform

/-- Normalization, positivity and exact squared displacement along the wave. -/
theorem perturb_data (t : ℝ) (ht : |t| ≤ 1/2) :
    (∀ i, 0 ≤ perturb t i) ∧ (∑ i, perturb t i) = 5 ∧
    (∑ i, (perturb t i - 1)^2) = 10*t^2 := by
  have hϕ := Real.one_lt_goldenRatio
  have h2 := Real.goldenRatio_lt_two
  constructor
  · intro i
    have hu : ∀ i : V, |(![2, Real.goldenRatio-1, -Real.goldenRatio, -Real.goldenRatio,
        Real.goldenRatio-1] : V → ℝ) i| ≤ 2 := by
      intro j
      fin_cases j <;> rw [abs_le] <;> constructor <;> norm_num <;> linarith
    have hv (u : ℝ) (h : |u| ≤ 2) : 0 ≤ 1 + t*u := by
      have ha : |t*u| ≤ 1/2 * 2 := by
        rw [abs_mul]
        exact mul_le_mul ht h (abs_nonneg _) (by norm_num)
      linarith [(abs_le.mp ha).1]
    rw [perturb_vec]
    exact hv _ (hu i)
  constructor
  · norm_num [perturb_vec, V, Fin.sum_univ_five]; ring
  · norm_num [perturb_vec, V, Fin.sum_univ_five]
    linear_combination 4*t^2 * Real.goldenRatio_sq

/-- The gap loss is at least quadratic and no more than quadratic along this family.
The first part supplies a valid lower bound, the second constrains every valid one. -/
theorem quadratic (t : ℝ) (ht : |t| ≤ 1/2) :
    Lower (perturb t) (lambda5 - 10*t^2) ∧
      ∀ g : ℝ, Lower (perturb t) g → g ≤ lambda5 - t^2/2 := by
  refine ⟨perturb_lower t, ?_⟩
  intro g hg
  rcases perturb_data t ht with ⟨_, hs, hd⟩
  by_cases h0 : 0 ≤ g
  · have h := stability_refined _ g hs hg
    rw [hd] at h
    linarith [sq_nonneg (1 - g * ((Real.goldenRatio+2)/5)),
      mul_nonneg h0 (sub_nonneg.mpr (gap_le _ g hs hg))]
  · have h2 := Real.goldenRatio_lt_two
    have hb := abs_le.mp ht
    unfold lambda5
    nlinarith [hb.1, hb.2]

end Rigid
#print axioms Rigid.gap_le
#print axioms Rigid.uniform
#print axioms Rigid.stability_refined
#print axioms Rigid.rigid
#print axioms Rigid.perturb_data
#print axioms Rigid.quadratic
