module

public import FastCount
public import HeightSearch

@[expose] public section

/-!
# Tunnell counts do not determine the least common denominator

Both areas below are odd, squarefree, congruent to 17 modulo 24 and realized
by rational right triangles. Their two representation numbers are positive
and equal in the required 2-to-1 ratio. The smallest possible common
denominators nevertheless differ by a factor of ten.
-/

namespace RiemannLab

open Tunnell

/-- Arithmetic and geometric data for the two examples. Each threshold is
an equivalence for *every* bound, so it rules out any smaller witness. -/
theorem same_counts_different_heights :
    Squarefree (41 : ℕ) ∧ Squarefree (65 : ℕ) ∧
    Odd (41 : ℕ) ∧ Odd (65 : ℕ) ∧
    41 % 24 = (17 : ℕ) ∧ 65 % 24 = (17 : ℕ) ∧
    R 2 8 41 = 32 ∧ R 2 32 41 = 16 ∧
    R 2 8 65 = 32 ∧ R 2 32 65 = 16 ∧
    HasArea 41 ∧ HasArea 65 ∧
    (∀ D, boundedHeight 41 D ↔ 60 ≤ D) ∧
    (∀ D, boundedHeight 65 D ↔ 6 ≤ D) := by
  have h41 : HasArea (↑(41 : ℕ)) := boundedHeight_area ((bounded_41 60).mpr le_rfl)
  have h65 : HasArea (↑(65 : ℕ)) := boundedHeight_area ((bounded_65 6).mpr le_rfl)
  refine ⟨by decide +kernel, by decide +kernel, ⟨20,rfl⟩, ⟨32,rfl⟩, rfl, rfl, ?_, ?_, ?_, ?_,
    by simpa using h41, by simpa using h65, bounded_41, bounded_65⟩
  · exact (fastCount_eq 2 8 41 (by decide) (by decide)).symm.trans
      (by decide +kernel : fastCount 2 8 41 = 32)
  · exact (fastCount_eq 2 32 41 (by decide) (by decide)).symm.trans
      (by decide +kernel : fastCount 2 32 41 = 16)
  · exact (fastCount_eq 2 8 65 (by decide) (by decide)).symm.trans
      (by decide +kernel : fastCount 2 8 65 = 32)
  · exact (fastCount_eq 2 32 65 (by decide) (by decide)).symm.trans
      (by decide +kernel : fastCount 2 32 65 = 16)

/-- Even on odd squarefree areas with triangles and have nonzero
balanced counts, the residue modulo 24 and both counts together cannot
determine the least common denominator. The input to the proposed
predictor omits n itself. -/
theorem no_height_predictor :
    ¬ ∃ f : ℕ → ℕ → ℕ → ℕ, ∀ n : ℕ, 0 < n → Squarefree n → Odd n → HasArea n →
      0 < R 2 32 n → R 2 8 n = 2 * R 2 32 n →
      ∀ D : ℕ, boundedHeight n D ↔ f (n % 24) (R 2 8 n) (R 2 32 n) ≤ D := by
  rintro ⟨f,h⟩
  obtain ⟨s,t,o,p,e,g,a,b,c,d,u,v,h41,h65⟩ := same_counts_different_heights
  have q := h 41 (by decide) s o (by simpa using u) (by norm_num [b]) (by norm_num [a,b]) 6
  have r := h 65 (by decide) t p (by simpa using v) (by norm_num [d]) (by norm_num [c,d]) 6
  simp only [Nat.cast_ofNat, e, a, b, h41] at q
  simp only [Nat.cast_ofNat, g, c, d, h65] at r
  exact (by decide : ¬ (60 : ℕ) ≤ 6) (q.mpr (r.mp le_rfl))

end RiemannLab

#print axioms RiemannLab.same_counts_different_heights
#print axioms RiemannLab.no_height_predictor
