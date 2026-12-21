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

/-- The supremum of the admissible variational lower bounds. -/
noncomputable def gap (w : ZMod n → ℝ) : ℝ := sSup {g : ℝ | Lower w g}

theorem gap_spec (hn : 3 ≤ n) (w : ZMod n → ℝ) (hw : ∑ i, w i = (n:ℝ))
    (h : ∃ g : ℝ, Lower w g) :
    Lower w (gap w) ∧ ∀ g : ℝ, Lower w g → g ≤ gap w := by
  sorry

theorem permute_wave (hn : Odd n) (t : ℝ) :
    ∃ σ : Equiv.Perm (ZMod n), (∀ i, σ i = 2 * i) ∧
      ∀ i, 1 + t * (X i ^ 2 - Y i ^ 2) = 1 + t * X (σ i) := by
  sorry

theorem loss_comparison (hn : 5 ≤ n) (ho : Odd n) (t : ℝ) (hp : 0 < t) (ht : t ≤ 1/4) :
    let w : ZMod n → ℝ := fun i => 1 + t * X i
    (∑ i, w i) = (n:ℝ) ∧ (∀ i, 0 < w i ∧ |w i - 1| ≤ t) ∧
    0 < gap w ∧ gap w < lam n ∧
    ∃ σ : Equiv.Perm (ZMod n), (∀ i, σ i = 2 * i) ∧
      0 < gap (w ∘ σ) ∧ gap (w ∘ σ) < lam n ∧
      lam n - gap w ≤ 8*t*(lam n - gap (w ∘ σ)) ∧
      t*(lam n - gap (w ∘ σ)) ≤ 5*(lam n - gap w) := by
  sorry

theorem unbounded_reordering (hn : 5 ≤ n) (ho : Odd n) (K δ : ℝ) (hK : 0 < K) (hδ : 0 < δ) :
    ∃ (w : ZMod n → ℝ) (σ : Equiv.Perm (ZMod n)),
      (∀ i, σ i = 2 * i) ∧ (∑ i, w i) = (n:ℝ) ∧ (∀ i, 0 < w i ∧ |w i - 1| < δ) ∧
      0 < gap w ∧ gap w < lam n ∧ 0 < gap (w ∘ σ) ∧ gap (w ∘ σ) < lam n ∧
      K * (lam n - gap w) < lam n - gap (w ∘ σ) := by
  sorry

theorem pentagon_125 :
    let w : ZMod 5 → ℝ := fun i => 1 + (1/1000) * X i
    (∑ i, w i) = 5 ∧ (∀ i, |w i - 1| ≤ 1/1000) ∧
    ∃ σ : Equiv.Perm (ZMod 5), (∀ i, σ i = 2 * i) ∧
      0 < lam 5 - gap w ∧ 125 * (lam 5 - gap w) ≤ lam 5 - gap (w ∘ σ) ∧
      0 < gap (w ∘ σ) := by
  sorry

end CycleOrder
