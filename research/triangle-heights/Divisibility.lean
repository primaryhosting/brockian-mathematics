module
public import SharpFamily
public import Progression

@[expose] public section

namespace RiemannLab.Height

/-- Each of the three automatic zero-count classes contains arbitrarily
large squarefree rational triangle areas whose least common denominator
exceeds any chosen bound and is divisible by any prescribed positive K.
The proof uses Dirichlet's theorem on primes in arithmetic progressions. -/
theorem minimum_divisible (K N c : ℕ) (hK : 0 < K) (hc : c = 5 ∨ c = 6 ∨ c = 7) :
    ∃ s D : ℕ, Squarefree s ∧ N < s ∧ s % 8 = c ∧
      (if s % 2 = 0 then
        Tunnell.R 4 8 ((s:ℤ) / 2) = 0 ∧ Tunnell.R 4 32 ((s:ℤ) / 2) = 0
       else Tunnell.R 2 8 (s:ℤ) = 0 ∧ Tunnell.R 2 32 (s:ℤ) = 0) ∧
      HasArea (s:ℚ) ∧ N < D ∧ K ∣ D ∧ (∀ B : ℕ, boundedHeight s B ↔ D ≤ B) := by
  let M := K * (N+1)
  have hM : N < M := by
    have := Nat.le_mul_of_pos_left (N+1) hK
    unfold M
    omega
  have hm : 0 < M := by omega
  obtain ⟨t,hp⟩ := progression M c hm (by omega)
  obtain ⟨s,D,hs,hgt,hmod,hd,hpos,he⟩ := sharp_family M c t hm hc hp
  refine ⟨s,D,hs,hM.trans hgt,hmod,?_,boundedHeight_area ((he D).mpr le_rfl),
    hM.trans_le (Nat.le_of_dvd hpos hd),dvd_trans (dvd_mul_right K (N+1)) hd,he⟩
  split
  · exact Tunnell.even_zero (s := (s:ℤ)) (by omega)
  · exact Tunnell.odd_zero (s := (s:ℤ)) (by omega)

end RiemannLab.Height

#print axioms RiemannLab.Height.minimum_divisible
