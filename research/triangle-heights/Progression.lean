module
public import Mathlib.NumberTheory.LSeries.PrimesInAP
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section

namespace RiemannLab.Height

/-- Dirichlet's theorem applied to the progression with step 16(4M)².
Its initial term is 1 modulo twice (4M)², hence coprime to the step. -/
theorem progression (M c : ℕ) (hM : 0 < M) (hc : 0 < c) :
    ∃ t : ℕ, Nat.Prime (1 + 2 * (4*M)^2 * (c+8*t)) := by
  let B := 2 * (4*M)^2
  let a := 1 + B*c
  have hB : Nat.Coprime a B :=
    (Nat.coprime_add_mul_left_left 1 B c).mpr (Nat.coprime_one_left B)
  have h2 : Nat.Coprime a 2 :=
    hB.of_dvd_right (dvd_mul_right 2 ((4*M)^2))
  have h8 : Nat.Coprime a 8 := h2.pow_right 3
  have hq : 8 * B ≠ 0 := by unfold B; positivity
  obtain ⟨p,hp,prime,cong⟩ :=
    Nat.forall_exists_prime_gt_and_modEq (a+c) hq (h8.mul_right hB)
  have hap : a ≤ p := (Nat.lt_add_of_pos_right hc).le.trans hp.le
  obtain ⟨t, ht⟩ := (Nat.modEq_iff_dvd' hap).mp cong.symm
  refine ⟨t, ?_⟩
  have he : 1 + 2 * (4*M)^2 * (c+8*t) = a + 8 * B * t := by
    unfold a B
    ring
  rwa [he, ← ht, Nat.add_sub_of_le hap]

end RiemannLab.Height

#print axioms RiemannLab.Height.progression
