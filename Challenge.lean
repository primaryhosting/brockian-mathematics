module
public import Mathlib

@[expose] public section

/-!
# The pentagon eigenvalue in graphs of paired units

For primes p greater than five we classify membership of the smallest positive
pentagon Laplacian eigenvalue in the real spectrum of the step-three graph
on residues a with a and a+2 units modulo 3p. The operator has diagonal two.
All references to roots concern real roots of characteristic polynomials.
-/

namespace Pentagon

/-- The two shifted residues must both be units. -/
def ok {M : ℕ} (a : ZMod M) : Prop := IsUnit a ∧ IsUnit (a+2)

/-- An eigenvector for 2I − adjacency, extended by zero off the surviving residues. -/
def HasMode (M : ℕ) (x : ℝ) : Prop :=
  ∃ f : ZMod M → ℝ, (∀ a, ¬ ok a → f a = 0) ∧ (∃ a, f a ≠ 0) ∧
    ∀ a, ok a → f (a + 3) + f (a - 3) = (2 - x) * f a

/-- Dirichlet recurrence on indices from zero to p, with a second cut at j. -/
def CutMode (p j : ℕ) (x : ℝ) : Prop :=
  ∃ f : ℕ → ℝ, f 0 = 0 ∧ f j = 0 ∧ f p = 0 ∧ (∃ i < p, f i ≠ 0) ∧
    ∀ i, 0 < i → i < p → i ≠ j → f (i + 1) + f (i - 1) = (2 - x) * f i

/-- Index of the second excluded residue along the step-three cycle. -/
def cut (p : ℕ) : ℕ :=
  if p % 3 = 1 then (2*p-2)/3 else (p-2)/3

/-- The four qualifying residue classes modulo fifteen. -/
def classes (p : ℕ) : Prop := p % 15 = 1 ∨ p % 15 = 2 ∨ p % 15 = 13 ∨ p % 15 = 14

-- Adapted from the sieve-spectrum package. Distinct steps require only M > 6.
open scoped Classical


/-- Real adjacency matrix on the admissible vertices, with steps of size three. -/
noncomputable def adj (M : ℕ) [NeZero M] :
    Matrix {a : ZMod M // ok a} {a : ZMod M // ok a} ℝ :=
  Matrix.of fun i j => if j.val = i.val - 3 ∨ j.val = i.val + 3 then 1 else 0

/-- The diagonal remains two even at vertices of degree less than two. -/
noncomputable def H (M : ℕ) [NeZero M] :
    Matrix {a : ZMod M // ok a} {a : ZMod M // ok a} ℝ :=
  (2 : ℝ) • (1 : Matrix _ _ ℝ) - adj M

/-- Laplacian of the cycle with edges 01, 12, 23, 34 and 40. -/
noncomputable def cycleH : Matrix (Fin 5) (Fin 5) ℝ :=
  !![ 2, -1,  0,  0, -1;
     -1,  2, -1,  0,  0;
      0, -1,  2, -1,  0;
      0,  0, -1,  2, -1;
     -1,  0,  0, -1,  2]

/-- The least positive eigenvalue of the five-cycle Laplacian. -/
theorem pentagon_min : 0 < 3 - Real.goldenRatio ∧
    cycleH.charpoly.eval (3 - Real.goldenRatio) = 0 ∧
    ∀ x : ℝ, 0 < x → cycleH.charpoly.eval x = 0 → 3 - Real.goldenRatio ≤ x := by
  sorry

/-- The same value in trigonometric form. -/
theorem reference : 2 - 2 * Real.cos (2 * Real.pi / 5) = 3 - Real.goldenRatio := by
  sorry

/-- Equivalence with an eigenfunction extended by zero at forbidden residues. -/
theorem charpoly_iff (M : ℕ) [NeZero M] (h6 : 6 < M) (x : ℝ) :
    (H M).charpoly.eval x = 0 ↔ HasMode M x := by
  sorry

/-- For primes above five, reduce the full graph to a recurrence with two cuts. -/
theorem cut_equiv (p : ℕ) (hp : p.Prime) (h5 : 5 < p) (x : ℝ) :
    HasMode (3*p) x ↔ CutMode p (cut p) x := by
  sorry

/-- Exactly four prime classes retain the pentagon eigenvalue. -/
theorem golden_iff (p : ℕ) [NeZero p] (hp : p.Prime) (h5 : 5 < p) :
    (H (3*p)).charpoly.eval (3 - Real.goldenRatio) = 0 ↔ classes p := by
  sorry

/-- The companion eigenvalue has the same criterion. -/
theorem companion_iff (p : ℕ) [NeZero p] (hp : p.Prime) (h5 : 5 < p) :
    (H (3*p)).charpoly.eval (2 - Real.goldenRatio) = 0 ↔ classes p := by
  sorry

/-- A factor of five excludes both values when the two directions are distinct. -/
theorem excluded (M : ℕ) [NeZero M] (h6 : 6 < M) (h5 : 5 ∣ M) :
    (H M).charpoly.eval (3 - Real.goldenRatio) ≠ 0 ∧
    (H M).charpoly.eval (2 - Real.goldenRatio) ≠ 0 := by
  sorry

/-- The pentagon value occurs at 39 and is absent at 195. -/
theorem listening_pair :
    (H 39).charpoly.eval (3 - Real.goldenRatio) = 0 ∧
    (H 195).charpoly.eval (3 - Real.goldenRatio) ≠ 0 := by
  sorry

/-- Every eigenfunction at the pentagon value is a scalar multiple of any nonzero one. -/
theorem mode_unique (p : ℕ) (hp : p.Prime) (h5 : 5 < p)
    (f g : ZMod (3*p) → ℝ)
    (f0 : ∀ a, ¬ ok a → f a = 0) (hf : ∃ a, f a ≠ 0)
    (rf : ∀ a, ok a → f (a + 3) + f (a - 3) = (2 - (3 - Real.goldenRatio)) * f a)
    (g0 : ∀ a, ¬ ok a → g a = 0)
    (rg : ∀ a, ok a → g (a + 3) + g (a - 3) = (2 - (3 - Real.goldenRatio)) * g a) :
    ∃ t : ℝ, ∀ a, g a = t * f a := by
  sorry

end Pentagon
