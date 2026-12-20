module
public import PrimeHeight
public import Mathlib.Tactic.NormNum.Prime

@[expose] public section

namespace RiemannLab.Height

/-- Two squarefree areas in the same class modulo 24 with identical zero
counts have minima differing by a factor of 980. -/
theorem zero_pair :
    Squarefree (6 : ℕ) ∧ Squarefree (28806 : ℕ) ∧ (28806 : ℕ) % 24 = 6 ∧
    Tunnell.R 4 8 3 = 0 ∧ Tunnell.R 4 32 3 = 0 ∧
    Tunnell.R 4 8 14403 = 0 ∧ Tunnell.R 4 32 14403 = 0 ∧
    (∀ B : ℕ, boundedHeight 6 B ↔ 1 ≤ B) ∧
    (∀ B : ℕ, boundedHeight 28806 B ↔ 980 ≤ B) := by
  have h6 : Squarefree (6 : ℕ) :=
    (Nat.squarefree_mul (show Nat.Coprime 2 3 by decide)).mpr
      ⟨Nat.prime_two.prime.squarefree, Nat.prime_three.prime.squarefree⟩
  have hp : Nat.Prime 4801 := by norm_num
  have hs : Squarefree (28806 : ℕ) :=
    (Nat.squarefree_mul (show Nat.Coprime 6 4801 by decide)).mpr
      ⟨h6, hp.prime.squarefree⟩
  obtain ⟨h₁,h₂⟩ := Tunnell.even_zero (s := 6) (by decide)
  obtain ⟨h₃,h₄⟩ := Tunnell.even_zero (s := 28806) (by decide)
  exact ⟨h6,hs,by decide,h₁,h₂,h₃,h₄,
    equality_threshold (D := 1) h6 Nat.prime_three (by decide) ⟨1, rfl⟩
      (by decide) (by decide),
    equality_threshold (D := 980) hs hp (by decide) ⟨2400, rfl⟩
      (by decide) (by decide)⟩

/-- An example in residue 7 whose minimum is exactly 6,096. -/
theorem minimum_6096 (B : ℕ) : boundedHeight 225799 B ↔ 6096 ≤ B := by
  have hp : Nat.Prime 32257 := by norm_num
  have hs : Squarefree (225799 : ℕ) :=
    (Nat.squarefree_mul (show Nat.Coprime 7 32257 by decide)).mpr
      ⟨(show Nat.Prime 7 by decide).prime.squarefree, hp.prime.squarefree⟩
  exact equality_threshold (D := 6096) hs hp (by decide) ⟨16128, rfl⟩
    (by decide) (by decide) B

end RiemannLab.Height

#print axioms RiemannLab.Height.zero_pair
#print axioms RiemannLab.Height.minimum_6096
