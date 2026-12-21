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

/-- The uniform value bounds every admissible g. -/
theorem gap_le (w : V → ℝ) (g : ℝ) (h : ∑ i, w i = 5) (hg : Lower w g) :
    g ≤ lambda5 := by
  sorry

/-- The uniform weights attain this bound. -/
theorem uniform : Lower (fun _ => 1) lambda5 := by
  sorry

/-- Inverse estimate for all real weights with sum five. -/
theorem stability_refined (w : V → ℝ) (g : ℝ) (hs : ∑ i, w i = 5)
    (hg : Lower w g) :
    (∑ i, (w i - 1)^2) + 5 * (1 - g * ((Real.goldenRatio+2)/5))^2 ≤ (20-8*g) * (lambda5 - g) := by
  sorry

/-- Uniqueness of the normalized optimum. -/
theorem rigid (w : V → ℝ) (hs : ∑ i, w i = 5) :
    Lower w lambda5 ↔ ∀ i, w i = 1 := by
  sorry

/-- The wave has nonnegative weights, sum five and squared displacement 10t². -/
theorem perturb_data (t : ℝ) (ht : |t| ≤ 1/2) :
    (∀ i, 0 ≤ perturb t i) ∧ (∑ i, perturb t i) = 5 ∧
    (∑ i, (perturb t i - 1)^2) = 10*t^2 := by
  sorry

/-- Two-sided control of the gap deficit along the wave. -/
theorem quadratic (t : ℝ) (ht : |t| ≤ 1/2) :
    Lower (perturb t) (lambda5 - 10*t^2) ∧
      ∀ g : ℝ, Lower (perturb t) g → g ≤ lambda5 - t^2/2 := by
  sorry

end Rigid
