module
public import PrimeHeight

@[expose] public section
namespace RiemannLab.Height

/-- Specialization to twice a prime. -/
theorem twice_prime_bound {p D : ℕ} (hp : p.Prime) (hp2 : Odd p)
    (h : boundedHeight (2*p) D) : p^2 ≤ 8*D^2 + 1 := by
  have hs : Squarefree (2*p) :=
    (Nat.squarefree_mul (Nat.coprime_two_left.mpr hp2)).mpr
      ⟨Nat.prime_two.prime.squarefree, hp.prime.squarefree⟩
  have hh := prime_bound hs hp (dvd_mul_left p 2) h
  apply Nat.le_of_mul_le_mul_left _ hp.pos
  nlinarith only [hh]

/-- The input here is the k = 0, residue 6 specialization of Tian,
Congruent Numbers and Heegner Points, Theorem 1.1. We take that
infinitude statement as a hypothesis, without formalizing the paper. -/
theorem realized_unbounded
    (family : ∀ M : ℕ, ∃ p > M, p.Prime ∧ p % 4 = 3 ∧ HasArea (↑(2*p : ℕ)))
    (D : ℕ) :
    ∃ p : ℕ, p.Prime ∧ p % 4 = 3 ∧ Squarefree (2*p) ∧
      Tunnell.R 4 8 (p:ℤ) = 0 ∧ Tunnell.R 4 32 (p:ℤ) = 0 ∧
      HasArea (↑(2*p : ℕ)) ∧ ¬ boundedHeight (2*p) D := by
  obtain ⟨p,hgt,hp,he,ht⟩ := family (3*D)
  have ho : Odd p := ⟨p/2, by omega⟩
  have hs : Squarefree (2*p) :=
    (Nat.squarefree_mul (Nat.coprime_two_left.mpr ho)).mpr
      ⟨Nat.prime_two.prime.squarefree, hp.prime.squarefree⟩
  have hn := Tunnell.even_zero (s := 2*(p:ℤ)) (by omega)
  rw [show 2*(p:ℤ)/2 = p by omega] at hn
  refine ⟨p,hp,he,hs,hn.1,hn.2,ht,?_⟩
  intro h
  have hh := twice_prime_bound hp ho h
  have hl := hp.two_le
  nlinarith

end RiemannLab.Height

#print axioms RiemannLab.Height.twice_prime_bound
#print axioms RiemannLab.Height.realized_unbounded
