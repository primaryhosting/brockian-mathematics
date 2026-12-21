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

theorem uniform (hn : 3 ≤ n) : Lower (fun _ : ZMod n => 1) (lam n) := by
  sorry

theorem gap_le (hn : 3 ≤ n) (w : ZMod n → ℝ) (g : ℝ)
    (hw : ∑ i, w i = (n : ℝ)) (hg : Lower w g) : g ≤ lam n := by
  sorry

theorem second_harmonic (hn : 3 ≤ n) (w : ZMod n → ℝ) (g : ℝ)
    (hw : ∑ i, w i = (n:ℝ)) (hg : Lower w g) :
    lam n ^ 2 * ((∑ i, w i * (X i^2 - Y i^2))^2 + (∑ i, w i * (2 * X i * Y i))^2)
      ≤ ((n:ℝ) * (lam n - g))^2 := by
  sorry

theorem fourier_stability (hn : 3 ≤ n) (w : ZMod n → ℝ) (g : ℝ)
    (hw : ∑ i, w i = (n:ℝ)) (hg : Lower w g) :
    (1 + Real.cos (theta n)) *
      (lam n ^ 2 * (∑ i, (w i - 1)^2) + (n:ℝ)*(lam n-g)^2) +
      2 * Real.cos (theta n)^2 * lam n *
        ((∑ i, w i * (X i^2 - Y i^2))^2 + (∑ i, w i * (2 * X i * Y i))^2) ≤
      (n:ℝ)*(lam n-g) * (2*(n:ℝ)-((n:ℝ)-1)*g) := by
  sorry

theorem rigid (hn : 3 ≤ n) (w : ZMod n → ℝ) (hw : ∑ i, w i = (n:ℝ)) :
    Lower w (lam n) ↔ ∀ i, w i = 1 := by
  sorry

theorem pentagon_correction_pos : 0 < (4 * lam 5 - 5)/5 := by
  sorry

theorem pentagon_sharpened (w : ZMod 5 → ℝ) (g : ℝ)
    (hw : ∑ i, w i = 5) (hg : Lower w g) :
    (∑ i, (w i-1)^2) + 5*(1-g/lam 5)^2 +
      ((4 * lam 5 - 5)/5) *
        ((∑ i, w i * (X i^2 - Y i^2))^2 + (∑ i, w i * (2 * X i * Y i))^2) ≤
    (20 - 8*g) * (lam 5 - g) := by
  sorry

theorem pentagon_value : lam 5 = (5 - Real.sqrt 5)/2 := by
  sorry

theorem linear_family (hn : 3 ≤ n) (t : ℝ) (ht : |t| ≤ 1) :
    let w : ZMod n → ℝ := fun i => 1 + t * (X i ^ 2 - Y i ^ 2)
    (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = (n : ℝ) ∧
    Lower w ((1 - |t|) * lam n) ∧
    ∀ g : ℝ, Lower w g → g ≤ (1 - |t|/2) * lam n := by
  sorry

end CycleStudy
