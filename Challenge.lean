module
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Data.Rat.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Finset.Prod
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Data.Int.Sqrt
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Tactic.Zify
public import Mathlib.NumberTheory.PythagoreanTriples
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.NumberTheory.LSeries.PrimesInAP

@[expose] public section

/-!
# Common denominators and Tunnell representation numbers

A common denominator must clear the two legs and the hypotenuse.
The analytic infinitude input appears as an explicit hypothesis in
realized_unbounded, for twice-prime areas only. The main theorem
minimum_divisible uses no such input and works in three residue classes.
No general Tunnell converse is a hypothesis.
-/

namespace RiemannLab

/-- Existence of positive rational legs and hypotenuse, with area n. -/
def HasArea (n : ℚ) : Prop :=
  ∃ a b c : ℚ, 0 < a ∧ 0 < b ∧ 0 < c ∧ a^2 + b^2 = c^2 ∧ a*b = 2*n

theorem reduce_to_squarefree {n : ℕ} (hn : 0 < n) :
    ∃ s k : ℕ, 0 < s ∧ 0 < k ∧ Squarefree s ∧ k^2*s = n ∧
      (HasArea n ↔ HasArea s) := by
  sorry

end RiemannLab

namespace Tunnell

/-- The finite search box for a ternary diagonal form. -/
def solutions (b c n : ℤ) : Finset (ℤ × ℤ × ℤ) :=
  let I := Finset.Icc (-n) n
  (I ×ˢ I ×ˢ I).filter fun t => t.1 ^ 2 + b * t.2.1 ^ 2 + c * t.2.2 ^ 2 = n

/-- The representation number for x² + b y² + c z² = n. -/
def R (b c n : ℤ) : ℕ := (solutions b c n).card

/-- For positive coefficients the finite search misses no integer solutions. -/
theorem mem_solutions {b c n x y z : ℤ} (hb : 0 < b) (hc : 0 < c) :
    (x, y, z) ∈ solutions b c n ↔ x ^ 2 + b * y ^ 2 + c * z ^ 2 = n := by
  sorry

/-- Solutions whose last coordinate is divisible by two. -/
def evenCount (b c n : ℤ) : ℕ :=
  ((solutions b c n).filter fun t => (2 : ℤ) ∣ t.2.2).card

/-- Solutions whose last coordinate is not divisible by two. -/
def oddCount (b c n : ℤ) : ℕ :=
  ((solutions b c n).filter fun t => ¬ (2 : ℤ) ∣ t.2.2).card

/-- The factor of two in the arithmetic test is equivalent to a parity balance. -/
theorem balance_iff {b c n : ℤ} (hb : 0 < b) (hc : 0 < c) :
    R b c n = 2 * R b (4*c) n ↔ evenCount b c n = oddCount b c n := by
  sorry

/-- The arithmetic equality only. No squarefreeness is needed to define it. -/
def balanced (s : ℤ) : Prop :=
  if s % 2 = 0 then R 4 8 (s / 2) = 2 * R 4 32 (s / 2)
  else R 2 8 s = 2 * R 2 32 s

end Tunnell

namespace Tunnell

/-- Possible signed coordinates when their term has coefficient k. -/
def coords (k n : ℕ) : Finset ℤ :=
  let r : ℤ := (n / k).sqrt
  Finset.Icc (-r) r

/-- Number of signed square roots of d. In particular zero has one. -/
def rootCount (d : ℤ) : ℕ :=
  let r := Int.sqrt d
  if r ^ 2 = d then (if r = 0 then 1 else 2) else 0

/-- Count the solutions of x² + b y² + c z² = n using bounded signed
coordinate pairs and exact integer square roots. -/
def fastCount (b c n : ℕ) : ℕ :=
  ∑ y ∈ coords b n, ∑ z ∈ coords c n, rootCount ((n : ℤ) - b * y ^ 2 - c * z ^ 2)

/-- The evaluator counts each signed ordered triple exactly once. -/
theorem fastCount_eq (b c n : ℕ) (hb : 0 < b) (hc : 0 < c) :
    fastCount b c n = R b c (n : ℤ) := by
  sorry

/-- Uniform bound on the number of candidate pairs, not the number of
individual bit operations. All four Tunnell forms satisfy the hypotheses. -/
theorem pairs_bound (b c n : ℕ) (hb : 2 ≤ b) (hc : 8 ≤ c) :
    (coords b n ×ˢ coords c n).card ≤ n + 4 * n.sqrt + 1 := by
  sorry

end Tunnell

namespace RiemannLab

/-- Certificate form of the common denominator constraint. -/
def boundedHeight (n D : ℕ) : Prop :=
  ∃ a b c d : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ d ≤ D ∧
    a^2 + b^2 = c^2 ∧ a*b = 2*n*d^2

/-- For a fixed leg product and a proposed first numerator, check the
other leg and hypotenuse. An inexact division fails before the square test. -/
def testLeg (m a : ℕ) : Bool :=
  let b := m / a
  if a*b = m then
    let r := a^2 + b^2
    decide (0 < b ∧ (Nat.sqrt r)^2 = r)
  else false

/-- Search positive leg numerators at most √m. -/
def legSearch (m : ℕ) : Bool :=
  (List.range m.sqrt).any (fun i => testLeg m (i+1))

/-- Search common denominators 1 through D inclusive. -/
def boundedSearch (n D : ℕ) : Bool :=
  (List.range D).any (fun i => legSearch (2*n*(i+1)^2))

/-- The Boolean procedure is sound and complete at every finite height. -/
theorem boundedSearch_iff (n D : ℕ) :
    boundedSearch n D = true ↔ boundedHeight n D := by
  sorry

/-- Equivalence with the rational formulation. The reduced denominator of each
side must divide one and the same positive integer d at most D. -/
theorem boundedHeight_iff_rational (n D : ℕ) :
    boundedHeight n D ↔
      ∃ u v w : ℚ, 0 < u ∧ 0 < v ∧ 0 < w ∧ u^2 + v^2 = w^2 ∧ u*v = 2*n ∧
        ∃ d : ℕ, 0 < d ∧ d ≤ D ∧ u.den ∣ d ∧ v.den ∣ d ∧ w.den ∣ d := by
  sorry

/-- Every rational triangle is eventually found. A negative result at fixed D
alone gives no obstruction at greater heights. -/
theorem hasArea_iff_search (n : ℕ) : HasArea n ↔ ∃ D : ℕ, boundedSearch n D = true := by
  sorry

end RiemannLab

namespace RiemannLab.Height

/-- The area of the integer triangle parametrized by u > v > 0. -/
def area (u v : ℕ) : ℕ := u * v * (u-v) * (u+v)

end RiemannLab.Height

namespace RiemannLab.Height

/-- The sieve window contains a solution precisely when some triangle
has a common denominator at most D, for each squarefree s ≤ N. -/
theorem window_iff {s N D : ℕ} (hs : Squarefree s) (hN : s ≤ N) :
    boundedHeight s D ↔
      ∃ u v r : ℕ, 0 < v ∧ v < u ∧ Nat.Coprime u v ∧ u%2 ≠ v%2 ∧
        0 < r ∧ r ≤ D ∧ u^3 ≤ N*D^2 + u ∧
        (v ≤ 4*(N*D^2)/(3*u^3) ∨ u-v ≤ 4*(N*D^2)/(3*u^3)) ∧
        area u v = s*r^2 := by
  sorry

end RiemannLab.Height

namespace RiemannLab.Height

/-- Any prime divisor of a squarefree area supplies a necessary lower
bound on the common denominator of the three sides. -/
theorem prime_bound {s D p : ℕ} (hs : Squarefree s) (hp : p.Prime) (hps : p ∣ s)
    (h : boundedHeight s D) : p^3 ≤ 4*s*D^2 + p := by
  sorry

/-- If an odd prime factor attains equality in the bound, an explicit
triangle realizes the minimum common denominator D. -/
theorem equality_threshold {s p D : ℕ} (hs : Squarefree s) (hp : p.Prime)
    (hps : p ∣ s) (ho : Odd p) (hd : 0 < D) (he : p^3 = 4*s*D^2 + p) (B : ℕ) :
    boundedHeight s B ↔ D ≤ B := by
  sorry

/-- An infinite class of squarefree inputs has identical zero counts
and defeats any fixed denominator cutoff. No existence of a rational
triangle on those inputs is assumed or concluded. -/
theorem beyond_every_cutoff (D : ℕ) :
    ∃ p > 3*D, p.Prime ∧ p % 4 = 3 ∧ Squarefree (2*p) ∧
      Tunnell.R 4 8 (p:ℤ) = 0 ∧ Tunnell.R 4 32 (p:ℤ) = 0 ∧
      ¬ boundedHeight (2*p) D := by
  sorry

end RiemannLab.Height

namespace RiemannLab.Height

/-- Specialization to twice a prime. -/
theorem twice_prime_bound {p D : ℕ} (hp : p.Prime) (hp2 : Odd p)
    (h : boundedHeight (2*p) D) : p^2 ≤ 8*D^2 + 1 := by
  sorry

/-- The input here is the k = 0, residue 6 specialization of Tian,
Congruent Numbers and Heegner Points, Theorem 1.1. We take that
infinitude statement as a hypothesis, without formalizing the paper. -/
theorem realized_unbounded
    (family : ∀ M : ℕ, ∃ p > M, p.Prime ∧ p % 4 = 3 ∧ HasArea (↑(2*p : ℕ)))
    (D : ℕ) :
    ∃ p : ℕ, p.Prime ∧ p % 4 = 3 ∧ Squarefree (2*p) ∧
      Tunnell.R 4 8 (p:ℤ) = 0 ∧ Tunnell.R 4 32 (p:ℤ) = 0 ∧
      HasArea (↑(2*p : ℕ)) ∧ ¬ boundedHeight (2*p) D := by
  sorry

end RiemannLab.Height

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
  sorry

/-- Even on odd squarefree areas with triangles and have nonzero
balanced counts, the residue modulo 24 and both counts together cannot
determine the least common denominator. The input to the proposed
predictor omits n itself. -/
theorem no_height_predictor :
    ¬ ∃ f : ℕ → ℕ → ℕ → ℕ, ∀ n : ℕ, 0 < n → Squarefree n → Odd n → HasArea n →
      0 < R 2 32 n → R 2 8 n = 2 * R 2 32 n →
      ∀ D : ℕ, boundedHeight n D ↔ f (n % 24) (R 2 8 n) (R 2 32 n) ≤ D := by
  sorry

end RiemannLab

namespace RiemannLab

open Tunnell

/-- Every positive squarefree input through 200 passing Tunnell's test
is the area of a rational right triangle. -/
theorem small_converse (n : ℕ) (hn : 0 < n) (hmax : n ≤ 200)
    (hs : Squarefree n) (hb : Tunnell.balanced n) : HasArea n := by
  sorry

end RiemannLab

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
  sorry

end RiemannLab.Height
