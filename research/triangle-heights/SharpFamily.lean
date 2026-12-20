module
public import PrimeHeight

@[expose] public section
namespace RiemannLab.Height

private theorem odd_square_factor {b j c : ℕ} (hc : c = 5 ∨ c = 6 ∨ c = 7)
    (h : b^2 * j % 8 = c) : j % 8 = c := by
  have hs : b^2 % 8 = 0 ∨ b^2 % 8 = 1 ∨ b^2 % 8 = 4 := by
    rw [sq, Nat.mul_mod]
    have : b%8 < 8 := Nat.mod_lt _ (by decide)
    interval_cases b % 8 <;> decide
  rw [Nat.mul_mod] at h
  rcases hs with h0 | h1 | h4
  · rw [h0, zero_mul] at h
    omega
  · rwa [h1, one_mul, Nat.mod_mod] at h
  · rw [h4] at h
    omega

/-- A prime in the indicated progression produces a squarefree triangle area
in the chosen residue class, with an exact least denominator divisible by M. -/
theorem sharp_family (M c t : ℕ) (hM : 0 < M) (hc : c = 5 ∨ c = 6 ∨ c = 7)
    (hp : Nat.Prime (1 + 2 * (4*M)^2 * (c+8*t))) :
    ∃ s D : ℕ, Squarefree s ∧ M < s ∧ s % 8 = c ∧ M ∣ D ∧ 0 < D ∧
      (∀ B : ℕ, boundedHeight s B ↔ D ≤ B) := by
  let u := c + 8*t
  let x := (4*M)^2 * u
  let p := 1 + 2*x
  have hp' : p.Prime := by simpa only [p,x,u,mul_assoc] using hp
  have hup : 0 < u := by unfold u; omega
  have hux : u ≤ x := Nat.le_mul_of_pos_left _ (by positivity)
  have hxp : x % 8 = 0 := Nat.mod_eq_zero_of_dvd ⟨2*M^2*u, by unfold x; ring⟩
  obtain ⟨j,b,hj,hb,hbj,hs⟩ := Nat.sq_mul_squarefree_of_pos
    (show 0 < u*(1+x) by positivity)
  have hcop : p.Coprime j := by
    apply hp'.coprime_iff_not_dvd.mpr
    intro h
    have hd : p ∣ u*(1+x) := hbj ▸ dvd_mul_of_dvd_right h (b^2)
    rcases hp'.dvd_mul.mp hd with hu | hv
    · have := Nat.le_of_dvd hup hu
      unfold p at this
      omega
    · have := Nat.le_of_dvd (show 0 < 1+x by omega) hv
      unfold p at this
      omega
  have hs' : Squarefree (p*j) := (Nat.squarefree_mul hcop).mpr ⟨hp'.prime.squarefree,hs⟩
  have hjc : j % 8 = c := by
    apply odd_square_factor (b := b) hc
    rw [hbj, Nat.mul_mod, Nat.add_mod 1 x, hxp]
    simp only [Nat.mod_eq_of_lt (show 1 < 8 by decide), add_zero, mul_one, Nat.mod_mod]
    unfold u
    omega
  have hsc : p*j % 8 = c := by
    have : p % 8 = 1 := by unfold p; omega
    rw [Nat.mul_mod, this, one_mul, Nat.mod_mod, hjc]
  have hd : 0 < 4*M*b := by positivity
  have hMs : M < p*j := by
    calc
      M ≤ 4*M := Nat.le_mul_of_pos_left _ (by decide)
      _ ≤ (4*M)^2 := by rw [sq]; exact Nat.le_mul_of_pos_right _ (by positivity)
      _ ≤ x := Nat.le_mul_of_pos_right _ hup
      _ < p := by unfold p; omega
      _ ≤ p*j := Nat.le_mul_of_pos_right _ hj
  refine ⟨p*j,4*M*b,hs',hMs,hsc,⟨4*b,by ring⟩,hd,?_⟩
  apply equality_threshold hs' hp' (dvd_mul_right _ _) ⟨x, by unfold p; omega⟩ hd
  calc
    p^3 = 4*p*x*(1+x)+p := by unfold p; ring
    _ = 4*p*(4*M)^2*(u*(1+x))+p := by unfold x; ring
    _ = 4*(p*j)*(4*M*b)^2+p := by rw [← hbj]; ring

end RiemannLab.Height

#print axioms RiemannLab.Height.sharp_family
