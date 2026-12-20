module
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Finset.Prod
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.IntervalCases

@[expose] public section

/-!
# A parity split for the ternary representation counts in Tunnell's test

Count ordered, signed integer triples, including zero coordinates.
Two ternary forms can be compared by splitting the representations of
one form into two classes according to the parity of the last coordinate.
This finite counting identity is independent of any rank conjecture.
-/

namespace Tunnell

/-- The finite search box for a ternary diagonal form. -/
def solutions (b c n : ℤ) : Finset (ℤ × ℤ × ℤ) :=
  let I := Finset.Icc (-n) n
  (I ×ˢ I ×ˢ I).filter fun t => t.1 ^ 2 + b * t.2.1 ^ 2 + c * t.2.2 ^ 2 = n

/-- The representation number for x² + b y² + c z² = n. -/
def R (b c n : ℤ) : ℕ := (solutions b c n).card

private theorem le_self_sq (t : ℤ) : t ≤ t ^ 2 := by
  by_cases h : t ≤ 0
  · exact le_trans h (sq_nonneg t)
  · have ht : 1 ≤ t := by omega
    nlinarith

private theorem bounded {t n : ℤ} (h : t ^ 2 ≤ n) : -n ≤ t ∧ t ≤ n := by
  have hp := le_self_sq t
  have hn := le_self_sq (-t)
  rw [neg_sq] at hn
  omega

/-- For positive coefficients the finite search misses no integer solutions. -/
theorem mem_solutions {b c n x y z : ℤ} (hb : 0 < b) (hc : 0 < c) :
    (x, y, z) ∈ solutions b c n ↔ x ^ 2 + b * y ^ 2 + c * z ^ 2 = n := by
  simp only [solutions, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  have hy : y ^ 2 ≤ b * y ^ 2 := by
    simpa using mul_le_mul_of_nonneg_right (show (1 : ℤ) ≤ b by omega) (sq_nonneg y)
  have hz : z ^ 2 ≤ c * z ^ 2 := by
    simpa using mul_le_mul_of_nonneg_right (show (1 : ℤ) ≤ c by omega) (sq_nonneg z)
  have hx0 := sq_nonneg x
  have hy0 := sq_nonneg y
  have hz0 := sq_nonneg z
  exact ⟨bounded (by omega), bounded (by omega), bounded (by omega)⟩

/-- Solutions whose last coordinate is divisible by two. -/
def evenCount (b c n : ℤ) : ℕ :=
  ((solutions b c n).filter fun t => (2 : ℤ) ∣ t.2.2).card

/-- Solutions whose last coordinate is not divisible by two. -/
def oddCount (b c n : ℤ) : ℕ :=
  ((solutions b c n).filter fun t => ¬ (2 : ℤ) ∣ t.2.2).card

/-- Doubling the third coordinate is a bijection onto the even class. -/
theorem even_eq {b c n : ℤ} (hb : 0 < b) (hc : 0 < c) :
    evenCount b c n = R b (4*c) n := by
  have hc' : 0 < 4*c := by omega
  unfold evenCount R
  symm
  refine Finset.card_bij (fun t _ => (t.1, t.2.1, 2 * t.2.2)) ?_ ?_ ?_
  · rintro ⟨x, y, z⟩ h
    have he := (mem_solutions hb hc').mp h
    apply Finset.mem_filter.mpr
    exact ⟨(mem_solutions hb hc).mpr (by dsimp; rw [← he]; ring), ⟨z, rfl⟩⟩
  · rintro ⟨x, y, z⟩ _ ⟨x', y', z'⟩ _ h
    simp only [Prod.mk.injEq] at h ⊢
    exact ⟨h.1, h.2.1, by omega⟩
  · rintro ⟨x, y, z⟩ h
    obtain ⟨hs, hd⟩ := Finset.mem_filter.mp h
    change (2 : ℤ) ∣ z at hd
    obtain ⟨w, rfl⟩ := hd
    have he := (mem_solutions hb hc).mp hs
    exact ⟨(x, y, w), (mem_solutions hb hc').mpr (by rw [← he]; ring), rfl⟩

theorem partition (b c n : ℤ) : evenCount b c n + oddCount b c n = R b c n := by
  exact Finset.card_filter_add_card_filter_not (s := solutions b c n) (fun t => 2 ∣ t.2.2)

/-- Decomposition into a representation number and the complementary class. -/
theorem split_count {b c n : ℤ} (hb : 0 < b) (hc : 0 < c) :
    R b c n = R b (4*c) n + oddCount b c n := by
  rw [← partition b c n, even_eq hb hc]

/-- The factor of two in the arithmetic test is equivalent to a parity balance. -/
theorem balance_iff {b c n : ℤ} (hb : 0 < b) (hc : 0 < c) :
    R b c n = 2 * R b (4*c) n ↔ evenCount b c n = oddCount b c n := by
  have he := even_eq (n := n) hb hc
  have hp := partition b c n
  omega

/-- In the odd branch, the target is the original squarefree integer. -/
theorem odd_form_balance (s : ℤ) :
    R 2 8 s = 2 * R 2 32 s ↔ evenCount 2 8 s = oddCount 2 8 s :=
  balance_iff (by decide) (by decide)

/-- In the even branch, divide both ternary equations by two first. -/
theorem even_form_balance (s : ℤ) :
    R 4 8 (s / 2) = 2 * R 4 32 (s / 2) ↔
      evenCount 4 8 (s / 2) = oddCount 4 8 (s / 2) :=
  balance_iff (by decide) (by decide)

private theorem square_residue (x : ℤ) :
    x ^ 2 % 8 = 0 ∨ x ^ 2 % 8 = 1 ∨ x ^ 2 % 8 = 4 := by
  have h : x ^ 2 % 8 = (x % 8 * (x % 8)) % 8 := by rw [sq, Int.mul_emod]
  rw [h]
  have hx : 0 ≤ x % 8 := by omega
  have hx' : x % 8 < 8 := by omega
  interval_cases (x % 8) <;> decide

private theorem both_zero {b n : ℤ} (hb : 0 < b)
    (h : ∀ x y z : ℤ, x ^ 2 + b * y ^ 2 + 8 * z ^ 2 ≠ n) :
    R b 8 n = 0 ∧ R b 32 n = 0 := by
  have hz : R b 8 n = 0 := by
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    rintro ⟨x, y, z⟩ hs
    exact h x y z ((mem_solutions hb (by decide)).mp hs)
  have hs : R b 8 n = R b 32 n + oddCount b 8 n :=
    split_count hb (by decide)
  omega

/-- At residues 5 and 7 modulo 8 the odd-branch counts both vanish. -/
theorem odd_zero {s : ℤ} (h : s % 8 = 5 ∨ s % 8 = 7) :
    R 2 8 s = 0 ∧ R 2 32 s = 0 := by
  apply both_zero (by decide)
  intro x y z
  have hx := square_residue x
  have hy := square_residue y
  omega

/-- At residue 6 modulo 8, the even-branch target is 3 modulo 4. -/
theorem even_zero {s : ℤ} (h : s % 8 = 6) :
    R 4 8 (s / 2) = 0 ∧ R 4 32 (s / 2) = 0 := by
  apply both_zero (by decide)
  intro x y z
  have hx := square_residue x
  omega

/-- The arithmetic equality only. No squarefreeness is needed to define it. -/
def balanced (s : ℤ) : Prop :=
  if s % 2 = 0 then R 4 8 (s / 2) = 2 * R 4 32 (s / 2)
  else R 2 8 s = 2 * R 2 32 s

/-- A shortcut for the counting test. This alone supplies no triangle. -/
theorem automatic_balance {s : ℤ} (h : s % 8 = 5 ∨ s % 8 = 6 ∨ s % 8 = 7) :
    balanced s := by
  unfold balanced
  split
  · obtain ⟨ha, hb⟩ := even_zero (s := s) (by omega)
    rw [ha, hb, mul_zero]
  · obtain ⟨ha, hb⟩ := odd_zero (s := s) (by omega)
    rw [ha, hb, mul_zero]

end Tunnell

#print axioms Tunnell.mem_solutions
#print axioms Tunnell.even_eq
#print axioms Tunnell.partition
#print axioms Tunnell.split_count
#print axioms Tunnell.balance_iff
#print axioms Tunnell.odd_form_balance
#print axioms Tunnell.even_form_balance
#print axioms Tunnell.odd_zero
#print axioms Tunnell.even_zero
#print axioms Tunnell.automatic_balance
