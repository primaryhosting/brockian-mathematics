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
# Relative gap stability and quadratic sharpness on weighted cycles

Vertices are residues modulo n. Weight w i is on the edge from i to i+1.
The gap is specified variationally on the subspace of zero mean.
-/
namespace CycleWave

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

theorem bounded (hn : 3 ≤ n) (w : ZMod n → ℝ) (g W : ℝ)
    (hw : ∑ i, w i = (n:ℝ)) (hg : Lower w g) (h0 : 0 ≤ g) (hW : ∀ i, w i ≤ W) :
    lam n * (∑ i, (w i - 1)^2) ≤ 2 * W * (n:ℝ) * (lam n - g) := by
  sorry

theorem separation (hn : 4 ≤ n) (x : ZMod n → ℝ) (hz : ∑ i, x i = 0)
    (hx : ∑ i, X i * x i = 0) (hy : ∑ i, Y i * x i = 0) :
    2 * lam n * (∑ i, x i * x i) ≤ ∑ i, (x i - x (i+1)) * (x i - x (i+1)) := by
  sorry

theorem wave_data (hn : 4 ≤ n) (t : ℝ) (ht : |t| ≤ 1/4) :
    (∀ i : ZMod n, 3/4 ≤ 1 + t*X i ∧ 1 + t*X i ≤ 5/4) ∧
    (∑ i : ZMod n, (1 + t * X i)) = (n:ℝ) ∧
    (∑ i : ZMod n, (1 + t * X i - 1)^2) = (n:ℝ) * t^2 / 2 := by
  sorry

theorem wave_quadratic (hn : 4 ≤ n) (t : ℝ) (ht : |t| ≤ 1/4) :
    Lower (fun i : ZMod n => 1 + t*X i) ((1-4*t^2)*lam n) ∧
    ∀ g : ℝ, Lower (fun i : ZMod n => 1 + t*X i) g → g ≤ (1-t^2/5)*lam n := by
  sorry

theorem capfree (hn : 3 ≤ n) (w : ZMod n → ℝ) (g ε : ℝ)
    (hw : ∑ i, w i = (n:ℝ)) (hg : Lower w g) (he : ε ≤ 1)
    (hnear : (1 - ε) * lam n ≤ g) :
    Real.sqrt ((∑ i, (w i - 1)^2) / (n:ℝ)) ≤
      ε * Real.sqrt ((n:ℝ) - 1) + Real.sqrt (((n:ℝ) - 1) * ε^2 + 2*ε) := by
  sorry

theorem pentagon_rms (w : ZMod 5 → ℝ) (g : ℝ) (hw : ∑ i, w i = 5)
    (hg : Lower w g) (hnear : 999/1000 * lam 5 ≤ g) :
    Real.sqrt ((∑ i, (w i - 1)^2) / 5) < 47/1000 := by
  sorry

end CycleWave
