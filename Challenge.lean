module
public import Mathlib
@[expose] public section

/-!
# One, three or five eigenvalues in a finite residue graph

Use only the residues a for which a and a+2 are units. Join residues
differing by three in either direction. H is twice the identity minus
this adjacency matrix. All statements about roots use the real numbers.
-/
namespace Wheel

variable {M : ℕ} [NeZero M]

/-- Both entries of the translated pair are units in the residue ring. -/
def ok (a : ZMod M) : Prop := IsUnit a ∧ IsUnit (a+2)

/-- A maximal consecutive run of exactly two vertices starts here. -/
def pair (a : ZMod M) : Prop := ok a ∧ ok (a+3) ∧ ¬ok (a-3) ∧ ¬ok (a+6)

/-- A nonzero eigenfunction extended by zero at discarded residues. -/
def eig (M : ℕ) [NeZero M] (x : ℝ) : Prop :=
  ∃ v : ZMod M → ℝ, (∃ a, v a ≠ 0) ∧ (∀ a, ¬ok a → v a = 0) ∧
    ∀ a, ok a → 2*v a - v (a-3) - v (a+3) = x * v a

open scoped Classical

/-- Real adjacency matrix on the admissible vertices, with steps of size three. -/
noncomputable def adj (M : ℕ) [NeZero M] :
    Matrix {a : ZMod M // ok a} {a : ZMod M // ok a} ℝ :=
  Matrix.of fun i j => if j.val = i.val - 3 ∨ j.val = i.val + 3 then 1 else 0

/-- The diagonal remains two even at vertices of degree less than two. -/
noncomputable def H (M : ℕ) [NeZero M] :
    Matrix {a : ZMod M // ok a} {a : ZMod M // ok a} ℝ :=
  (2 : ℝ) • (1 : Matrix _ _ ℝ) - adj M

omit [NeZero M] in
theorem cap (h15 : 15 ∣ M) (a : ZMod M) :
    ¬(ok a ∧ ok (a+3) ∧ ok (a+6) ∧ ok (a+9)) := by
  sorry

theorem pair_iff (h15 : 15 ∣ M) (ho : Odd M) :
    (∃ a : ZMod M, pair a) ↔ ∃ p : ℕ, p.Prime ∧ 7 ≤ p ∧ p ∣ M := by
  sorry

theorem H_symm : (H M).IsSymm := by
  sorry

/-- A real root of the restricted characteristic polynomial is equivalent to a
nonzero solution of the pointwise equations with zero boundary values. -/
theorem spec_iff (h15 : 15 ∣ M) (x : ℝ) : (H M).charpoly.eval x = 0 ↔ eig M x := by
  sorry

/-- For an even modulus the two neighbors of each surviving residue are excluded. -/
theorem even_spectrum (h15 : 15 ∣ M) (he : Even M) (x : ℝ) :
    (H M).charpoly.eval x = 0 ↔ x = 2 := by
  sorry

/-- For every odd multiple of 15, the three eigenvalues from a three-vertex path
occur. Exactly the other two values require a prime divisor of size at least 7. -/
theorem odd_spectrum (h15 : 15 ∣ M) (ho : Odd M) (x : ℝ) :
    (H M).charpoly.eval x = 0 ↔
      x = 2 ∨ (x = 2 - Real.sqrt 2 ∨ x = 2 + Real.sqrt 2) ∨
        ((x = 1 ∨ x = 3) ∧ ∃ p : ℕ, p.Prime ∧ 7 ≤ p ∧ p ∣ M) := by
  sorry

/-- The three-value case. -/
theorem three_spectrum (h15 : 15 ∣ M) (ho : Odd M)
    (hs : ∀ p : ℕ, p.Prime → p ∣ M → p < 7) (x : ℝ) :
    (H M).charpoly.eval x = 0 ↔ x = 2 ∨ x = 2 - Real.sqrt 2 ∨ x = 2 + Real.sqrt 2 := by
  sorry

/-- The five-value case. -/
theorem five_spectrum (h15 : 15 ∣ M) (ho : Odd M)
    (hl : ∃ p : ℕ, p.Prime ∧ 7 ≤ p ∧ p ∣ M) (x : ℝ) :
    (H M).charpoly.eval x = 0 ↔
      x ∈ ({2 - Real.sqrt 2, 1, 2, 3, 2 + Real.sqrt 2} : Set ℝ) := by
  sorry

/-- Count distinct real roots. Repeated eigenvalues are counted only once. -/
theorem spectrum_size (h15 : 15 ∣ M) :
    {x : ℝ | (H M).charpoly.eval x = 0}.ncard =
      if Even M then 1 else if ∃ p : ℕ, p.Prime ∧ 7 ≤ p ∧ p ∣ M then 5 else 3 := by
  sorry

end Wheel
