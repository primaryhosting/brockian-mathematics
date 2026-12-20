module
public import Euclid
public import HeightSearch
public import TunnellSplit
public import Mathlib.Data.Nat.Factorial.Basic

@[expose] public section

namespace RiemannLab.Height

/-- The value of t(w²−t²) on 1 ≤ t < w is at least w²−1. -/
private theorem cubic {t w : ℕ} (ht : 0 < t) (hw : t < w) :
    w^3 + w*t^3 ≤ w + w^3*t := by
  have h1 : t^2+t+1 ≤ w^2 := by nlinarith
  have h2 := Nat.mul_le_mul_left (t-1) h1
  have h3 : w^2 + t^3 ≤ 1 + w^2*t := by
    zify [ht] at h2 ⊢
    linarith
  linarith [Nat.mul_le_mul_left w h3]

/-- At fixed sum u+v, consecutive parameters give the integer
lower bound. This is sharp when the sum is odd. -/
theorem sum_bound {u v : ℕ} (hv : 0 < v) (h : v < u) :
    (u+v)^3 ≤ 4 * area u v + (u+v) := by
  have hh := cubic (w := u+v) (t := u-v) (by omega) (by omega)
  unfold area
  zify [h.le] at hh ⊢
  linarith

private theorem smaller_cubic {p w : ℕ} (h : p ≤ w) (hp : 0 < p) :
    p^3 + w ≤ w^3 + p := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  have hx : k ≤ k*p^2 := Nat.le_mul_of_pos_right k (by positivity)
  nlinarith only [hx, Nat.zero_le (k*p^2), Nat.zero_le (k^2*p), Nat.zero_le (k^3)]

/-- A prime factor of the area must divide one of u,v,u-v,u+v. -/
theorem prime_area {u v p : ℕ} (hv : 0 < v) (h : v < u) (hp : p.Prime)
    (hd : p ∣ area u v) : p^3 ≤ 4 * area u v + p := by
  have hw : p ≤ u+v := by
    unfold area at hd
    simp only [hp.dvd_mul] at hd
    rcases hd with ((ha|hb)|hc)|hd
    · have := Nat.le_of_dvd (hv.trans h) ha
      omega
    · have := Nat.le_of_dvd hv hb
      omega
    · have := Nat.le_of_dvd (Nat.sub_pos_of_lt h) hc
      omega
    · exact Nat.le_of_dvd (by omega) hd
  have := smaller_cubic hw hp.pos
  have := sum_bound hv h
  omega

private theorem has_factor_three_mod_four (n : ℕ) (hn : n % 4 = 3) :
    ∃ p : ℕ, Nat.Prime p ∧ p % 4 = 3 ∧ p ∣ n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hp : n.Prime
    · exact ⟨n,hp,hn,dvd_refl _⟩
    obtain ⟨a, had, ha, han⟩ := Nat.exists_dvd_of_not_prime2 (by omega : 2 ≤ n) hp
    obtain ⟨b,rfl⟩ := had
    have hb : b < a*b := by nlinarith
    rw [Nat.mul_mod] at hn
    have hx : a % 4 = 3 ∨ b % 4 = 3 := by
      have hm : a%4 < 4 := Nat.mod_lt _ (by decide)
      have hk : b%4 < 4 := Nat.mod_lt _ (by decide)
      interval_cases a%4 <;> interval_cases b%4 <;> norm_num at *
    rcases hx with hx|hx
    · obtain ⟨p,hp,he,hd⟩ := ih a han hx
      exact ⟨p,hp,he,dvd_mul_of_dvd_left hd _⟩
    · obtain ⟨p,hp,he,hd⟩ := ih b hb hx
      exact ⟨p,hp,he,dvd_mul_of_dvd_right hd _⟩

/-- An elementary source of arbitrarily large primes in the class 3 mod 4. -/
theorem larger_three_mod_four (N : ℕ) : ∃ p > N, Nat.Prime p ∧ p % 4 = 3 := by
  have h := Nat.factorial_pos N
  obtain ⟨p,hp,he,hd⟩ := has_factor_three_mod_four (4*N.factorial-1) (by omega)
  refine ⟨p, ?_, hp, he⟩
  by_contra! he'
  have hq := Nat.dvd_factorial hp.pos he'
  have hr := Nat.dvd_sub (dvd_mul_of_dvd_right hq 4) hd
  have ht : 4*N.factorial-(4*N.factorial-1)=1 := by omega
  rw [ht] at hr
  exact hp.not_dvd_one hr

/-- Any prime divisor of a squarefree area supplies a necessary lower
bound on the common denominator of the three sides. -/
theorem prime_bound {s D p : ℕ} (hs : Squarefree s) (hp : p.Prime) (hps : p ∣ s)
    (h : boundedHeight s D) : p^3 ≤ 4*s*D^2 + p := by
  obtain ⟨u,v,d,hv,hu,_,hd,he⟩ := of_bounded hs h
  have had : p ∣ area u v := he.symm ▸ dvd_mul_of_dvd_left hps (d^2)
  have hh := prime_area hv hu hp had
  rw [he, ← mul_assoc] at hh
  exact hh.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hd 2)) _)

/-- If an odd prime factor attains equality in the bound, an explicit
triangle realizes the minimum common denominator D. -/
theorem equality_threshold {s p D : ℕ} (hs : Squarefree s) (hp : p.Prime)
    (hps : p ∣ s) (ho : Odd p) (hd : 0 < D) (he : p^3 = 4*s*D^2 + p) (B : ℕ) :
    boundedHeight s B ↔ D ≤ B := by
  constructor
  · intro h
    have hh := prime_bound hs hp hps h
    have hs0 : 0 < s := Nat.pos_of_ne_zero hs.ne_zero
    have hx : D^2 ≤ B^2 := Nat.le_of_mul_le_mul_left (by omega : 4*s*D^2 ≤ 4*s*B^2)
      (by positivity)
    exact Nat.le_of_not_gt (fun hg => (Nat.pow_lt_pow_left hg (by decide : 2 ≠ 0)).not_ge hx)
  · intro h
    obtain ⟨k,hk⟩ := ho
    have hh := hp.two_le
    have hk0 : 0 < k := by omega
    refine ⟨p, 2*k*(k+1), 2*k*(k+1)+1, D, hp.pos, by positivity, by positivity, hd, h, ?_, ?_⟩
    · rw [hk]
      ring
    · rw [hk] at he ⊢
      linarith

/-- An infinite class of squarefree inputs has identical zero counts
and defeats any fixed denominator cutoff. No existence of a rational
triangle on those inputs is assumed or concluded. -/
theorem beyond_every_cutoff (D : ℕ) :
    ∃ p > 3*D, p.Prime ∧ p % 4 = 3 ∧ Squarefree (2*p) ∧
      Tunnell.R 4 8 (p:ℤ) = 0 ∧ Tunnell.R 4 32 (p:ℤ) = 0 ∧
      ¬ boundedHeight (2*p) D := by
  obtain ⟨p,hgt,hp,he⟩ := larger_three_mod_four (3*D)
  have hodd : Odd p := ⟨p/2, by omega⟩
  have hs : Squarefree (2*p) :=
    (Nat.squarefree_mul (Nat.coprime_two_left.mpr hodd)).mpr
      ⟨Nat.prime_two.prime.squarefree, hp.prime.squarefree⟩
  have hn := Tunnell.even_zero (s := 2*(p:ℤ)) (by omega)
  rw [show 2*(p:ℤ)/2 = p by omega] at hn
  refine ⟨p,hgt,hp,he,hs,hn.1,hn.2,?_⟩
  intro h
  have ht := prime_bound hs hp (dvd_mul_left p 2) h
  have hc : p^2 ≤ 8*D^2 + 1 := by
    apply Nat.le_of_mul_le_mul_left _ hp.pos
    nlinarith only [ht]
  have hl := hp.two_le
  nlinarith

end RiemannLab.Height

#print axioms RiemannLab.Height.prime_bound
#print axioms RiemannLab.Height.equality_threshold
#print axioms RiemannLab.Height.beyond_every_cutoff
