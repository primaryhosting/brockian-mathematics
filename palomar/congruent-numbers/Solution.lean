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
Rational right triangle certificates. No assumption about L-functions is used.
The area equation is doubled to avoid rounding and division by two.
-/
namespace RiemannLab

def HasArea (n : ℚ) : Prop :=
  ∃ a b c : ℚ, 0 < a ∧ 0 < b ∧ 0 < c ∧ a^2 + b^2 = c^2 ∧ a*b = 2*n

theorem scale_area {n k : ℚ} (hk : 0 < k) (h : HasArea n) : HasArea (k^2 * n) := by
  obtain ⟨a,b,c,ha,hb,hc,hr,hs⟩ := h
  refine ⟨k*a,k*b,k*c,mul_pos hk ha,mul_pos hk hb,mul_pos hk hc,?_,?_⟩
  · rw [mul_pow, mul_pow, mul_pow, ← mul_add, hr]
  · rw [mul_mul_mul_comm, ← sq, hs]
    ring

theorem scale_iff {n k : ℚ} (hk : 0 < k) : HasArea (k^2 * n) ↔ HasArea n := by
  refine ⟨fun h => ?_, scale_area hk⟩
  have h' := scale_area (inv_pos.mpr hk) h
  rwa [← mul_assoc, inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hk.ne'), one_mul] at h'

theorem reduce_to_squarefree {n : ℕ} (hn : 0 < n) :
    ∃ s k : ℕ, 0 < s ∧ 0 < k ∧ Squarefree s ∧ k^2*s = n ∧
      (HasArea n ↔ HasArea s) := by
  obtain ⟨s,k,hs,hk,h,hsf⟩ := Nat.sq_mul_squarefree_of_pos hn
  refine ⟨s,k,hs,hk,hsf,h,?_⟩
  rw [← h, Nat.cast_mul, Nat.cast_pow]
  exact scale_iff (by exact_mod_cast hk)

/-- Verify a proposed rational triangle using only its integer numerators,
common denominator, and two polynomial identities. -/
theorem of_certificate (n a b c d : ℕ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hr : a^2 + b^2 = c^2) (hs : a*b = 2*n*d^2) : HasArea n := by
  refine ⟨(a:ℚ)/d,(b:ℚ)/d,(c:ℚ)/d,by positivity,by positivity,by positivity,?_,?_⟩
  · rw [div_pow, div_pow, div_pow, ← add_div]
    exact congrArg (fun x : ℚ => x / d^2) (by exact_mod_cast hr : (a:ℚ)^2 + b^2 = c^2)
  · have hd' : (d:ℚ)^2 ≠ 0 := by positivity
    rw [div_mul_div_comm, ← sq, div_eq_iff hd']
    exact_mod_cast hs

theorem area_five : HasArea 5 := by
  exact of_certificate 5 9 40 41 6 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

end RiemannLab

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

/-!
# A bounded two-coordinate algorithm for ternary representation numbers

The evaluator visits the signed y and z intervals, never materializing
a set of triples. For each pair a single integer square root test counts
the admissible x coordinates. The correctness theorem includes n = 0.
-/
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

private def roots (d : ℤ) : Finset ℤ :=
  let r := Int.sqrt d
  if r ^ 2 = d then {r, -r} else ∅

private theorem mem_roots {d x : ℤ} : x ∈ roots d ↔ x ^ 2 = d := by
  unfold roots
  dsimp only
  split
  next h =>
    rw [Finset.mem_insert, Finset.mem_singleton, ← sq_eq_sq_iff_eq_or_eq_neg, h]
  next h =>
    simp only [Finset.notMem_empty, false_iff]
    intro he
    apply h
    rw [← he, sq x, sq, Int.sqrt_eq, ← Int.natCast_mul, Int.natAbs_mul_self]

private theorem rootCount_eq (d : ℤ) : rootCount d = (roots d).card := by
  unfold rootCount roots
  dsimp only
  split
  · split
    next h => simp [h]
    next h => exact (Finset.card_pair (by omega : Int.sqrt d ≠ -Int.sqrt d)).symm
  · exact Finset.card_empty.symm

private theorem mem_coords {k n : ℕ} {v : ℤ} (hk : 0 < k)
    (h : (k : ℤ) * v ^ 2 ≤ n) : v ∈ coords k n := by
  have hm : v.natAbs ^ 2 * k ≤ n := by
    rw [mul_comm]
    rw [← Int.natAbs_pow_two v] at h
    exact_mod_cast h
  have hs := Nat.le_sqrt'.mpr ((Nat.le_div_iff_mul_le hk).mpr hm)
  simp only [coords, Finset.mem_Icc]
  rcases Int.natAbs_eq v with hp | hp <;> omega

/-- The evaluator counts each signed ordered triple exactly once. -/
theorem fastCount_eq (b c n : ℕ) (hb : 0 < b) (hc : 0 < c) :
    fastCount b c n = R b c (n : ℤ) := by
  have hb' : (0 : ℤ) < b := by omega
  have hc' : (0 : ℤ) < c := by omega
  have hm : Set.MapsTo Prod.snd (↑(solutions b c n) : Set (ℤ × ℤ × ℤ))
      (↑(coords b n ×ˢ coords c n) : Set (ℤ × ℤ)) := by
    rintro ⟨x,y,z⟩ h
    have he := (mem_solutions hb' hc').mp h
    have hx := sq_nonneg x
    have hy := mul_nonneg hb'.le (sq_nonneg y)
    have hz := mul_nonneg hc'.le (sq_nonneg z)
    exact Finset.mem_product.mpr ⟨mem_coords (v := y) hb (by omega), mem_coords (v := z) hc (by omega)⟩
  unfold R fastCount
  rw [Finset.card_eq_sum_card_fiberwise hm, Finset.sum_product]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => ?_
  rw [rootCount_eq]
  refine Finset.card_bij (fun x _ => (x,y,z)) ?_ ?_ ?_
  · intro x h
    have he := mem_roots.mp h
    exact Finset.mem_filter.mpr ⟨(mem_solutions hb' hc').mpr (by omega),rfl⟩
  · intro x _ x' _ he
    exact congrArg Prod.fst he
  · rintro ⟨x,y',z'⟩ h
    obtain ⟨hm,he⟩ := Finset.mem_filter.mp h
    have hf := (mem_solutions hb' hc').mp hm
    change (y',z') = (y,z) at he
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    exact ⟨x,mem_roots.mpr (by omega),rfl⟩

/-- Exact size of the rectangle scanned by the evaluator. -/
theorem pairs_card (b c n : ℕ) :
    (coords b n ×ˢ coords c n).card =
      (2 * (n / b).sqrt + 1) * (2 * (n / c).sqrt + 1) := by
  simp only [Finset.card_product, coords, Int.card_Icc]
  congr 1 <;> omega

/-- Uniform bound on the number of candidate pairs, not the number of
individual bit operations. All four Tunnell forms satisfy the hypotheses. -/
theorem pairs_bound (b c n : ℕ) (hb : 2 ≤ b) (hc : 8 ≤ c) :
    (coords b n ×ˢ coords c n).card ≤ n + 4 * n.sqrt + 1 := by
  rw [pairs_card]
  have hu := Nat.sqrt_le_sqrt (Nat.div_le_self n b)
  have hv := Nat.sqrt_le_sqrt (Nat.div_le_self n c)
  have hx : (n / b).sqrt ^ 2 * 2 ≤ n := by
    exact (Nat.mul_le_mul_left _ hb).trans
      ((Nat.le_div_iff_mul_le (show 0 < b by omega)).mp (Nat.sqrt_le' _))
  have hy : (n / c).sqrt ^ 2 * 8 ≤ n := by
    exact (Nat.mul_le_mul_left _ hc).trans
      ((Nat.le_div_iff_mul_le (show 0 < c by omega)).mp (Nat.sqrt_le' _))
  have hxy : 4 * (n / b).sqrt * (n / c).sqrt ≤ n := by
    have H : 4 * (n / b).sqrt * (n / c).sqrt ≤
        (n / b).sqrt ^ 2 + 4 * (n / c).sqrt ^ 2 := by
      exact_mod_cast (show 4 * ((n / b).sqrt : ℤ) * ((n / c).sqrt : ℤ) ≤
          ((n / b).sqrt : ℤ) ^ 2 + 4 * ((n / c).sqrt : ℤ) ^ 2 from by
        nlinarith only [sq_nonneg (((n / b).sqrt : ℤ) - 2 * ((n / c).sqrt : ℤ))])
    omega
  nlinarith only [hxy, hu, hv]

end Tunnell

/-!
# Minimal common denominators of rational right triangles

A triangle has common denominator at most D when some integer 1 ≤ d ≤ D
clears all three side lengths. For area n, integer numerators a,b,c
then satisfy a*b = 2*n*d². One leg numerator is at most √(2*n*d²).
Testing this short range, followed by division and an exact square test,
gives a decision procedure for the bounded problem.
-/
namespace RiemannLab

/-- Certificate form of the common denominator constraint. -/
def boundedHeight (n D : ℕ) : Prop :=
  ∃ a b c d : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ d ≤ D ∧
    a^2 + b^2 = c^2 ∧ a*b = 2*n*d^2

/-- An integer certificate gives a triangle of the claimed area. -/
theorem boundedHeight_area {n D : ℕ} (h : boundedHeight n D) : HasArea n := by
  obtain ⟨a,b,c,d,ha,hb,hc,hd,_,hr,hs⟩ := h
  exact of_certificate n a b c d ha hb hc hd hr hs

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

private theorem leg_pass {m a b c : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hr : a^2 + b^2 = c^2) (hs : a*b = m) : testLeg m a = true := by
  unfold testLeg
  have hdiv : m / a = b := by rw [← hs, Nat.mul_div_cancel_left b ha]
  simp only [hdiv, hs, ↓reduceIte, decide_eq_true_eq]
  exact ⟨hb, by rw [hr, Nat.sqrt_eq']⟩

private theorem legSearch_iff (m : ℕ) :
    legSearch m = true ↔
      ∃ a b c : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧ a^2+b^2 = c^2 ∧ a*b = m := by
  simp only [legSearch, List.any_eq_true, List.mem_range]
  constructor
  · rintro ⟨i, _, hi⟩
    simp only [testLeg] at hi
    split at hi
    · rename_i hs
      obtain ⟨hb, hr⟩ := of_decide_eq_true hi
      refine ⟨i+1, m/(i+1), Nat.sqrt ((i+1)^2+(m/(i+1))^2),
        by omega, hb, Nat.sqrt_pos.mpr (by positivity), hr.symm, hs⟩
    · contradiction
  · rintro ⟨a,b,c,ha,hb,_,hr,hs⟩
    rcases Nat.le_sqrt_of_eq_mul hs.symm with h | h
    · refine ⟨a-1, by omega, ?_⟩
      rw [Nat.sub_add_cancel ha]
      exact leg_pass ha hb hr hs
    · refine ⟨b-1, by omega, ?_⟩
      rw [Nat.sub_add_cancel hb]
      exact leg_pass hb ha ((add_comm _ _).trans hr) ((mul_comm _ _).trans hs)

/-- The Boolean procedure is sound and complete at every finite height. -/
theorem boundedSearch_iff (n D : ℕ) :
    boundedSearch n D = true ↔ boundedHeight n D := by
  simp only [boundedSearch, List.any_eq_true, List.mem_range, legSearch_iff]
  constructor
  · rintro ⟨i, hi, a,b,c,ha,hb,hc,hr,hs⟩
    exact ⟨a,b,c,i+1,ha,hb,hc,by omega,by omega,hr,hs⟩
  · rintro ⟨a,b,c,d,ha,hb,hc,hd,hD,hr,hs⟩
    refine ⟨d-1, by omega, a,b,c,ha,hb,hc,hr,?_⟩
    rwa [Nat.sub_add_cancel hd]

private theorem den_div_dvd (x d : ℕ) : ((x : ℚ) / d).den ∣ d := by
  have h := Rat.den_dvd (x : ℤ) (d : ℤ)
  rw [Rat.divInt_eq_div, Int.cast_natCast, Int.cast_natCast, Int.natCast_dvd_natCast] at h
  exact h

private theorem clear_den {u : ℚ} {d : ℕ} (hu : 0 < u) (hd : 0 < d) (h : u.den ∣ d) :
    ∃ a : ℕ, 0 < a ∧ (a : ℚ) = u * d := by
  obtain ⟨k, rfl⟩ := h
  have hnum := Rat.num_pos.mpr hu
  have hk : 0 < k := Nat.pos_of_mul_pos_left hd
  refine ⟨u.num.toNat * k, Nat.mul_pos (by omega) hk, ?_⟩
  rw [Nat.cast_mul, Nat.cast_mul, ← mul_assoc, Rat.mul_den_eq_num]
  congr 1
  exact_mod_cast (Int.toNat_of_nonneg hnum.le)

/-- Equivalence with the rational formulation. The reduced denominator of each
side must divide one and the same positive integer d at most D. -/
theorem boundedHeight_iff_rational (n D : ℕ) :
    boundedHeight n D ↔
      ∃ u v w : ℚ, 0 < u ∧ 0 < v ∧ 0 < w ∧ u^2 + v^2 = w^2 ∧ u*v = 2*n ∧
        ∃ d : ℕ, 0 < d ∧ d ≤ D ∧ u.den ∣ d ∧ v.den ∣ d ∧ w.den ∣ d := by
  constructor
  · rintro ⟨a,b,c,d,ha,hb,hc,hd,hD,hr,hs⟩
    refine ⟨a/d,b/d,c/d,by positivity,by positivity,by positivity,?_,?_,
      d,hd,hD,den_div_dvd a d,den_div_dvd b d,den_div_dvd c d⟩
    · rw [div_pow, div_pow, div_pow, ← add_div]
      exact congrArg (fun x : ℚ => x / d^2) (by exact_mod_cast hr : (a:ℚ)^2 + b^2 = c^2)
    · have hd' : (d:ℚ)^2 ≠ 0 := by positivity
      rw [div_mul_div_comm, ← sq, div_eq_iff hd']
      exact_mod_cast hs
  · rintro ⟨u,v,w,hu,hv,hw,hr,hs,d,hd,hD,du,dv,dw⟩
    obtain ⟨a,ha,ha'⟩ := clear_den hu hd du
    obtain ⟨b,hb,hb'⟩ := clear_den hv hd dv
    obtain ⟨c,hc,hc'⟩ := clear_den hw hd dw
    refine ⟨a,b,c,d,ha,hb,hc,hd,hD,?_,?_⟩
    · apply Nat.cast_injective (R := ℚ)
      rw [Nat.cast_add, Nat.cast_pow, Nat.cast_pow, Nat.cast_pow, ha', hb', hc',
        mul_pow, mul_pow, mul_pow, ← add_mul, hr]
    · apply Nat.cast_injective (R := ℚ)
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, ha', hb',
        mul_mul_mul_comm, hs, sq]

/-- Every rational triangle is eventually found. A negative result at fixed D
alone gives no obstruction at greater heights. -/
theorem hasArea_iff_search (n : ℕ) : HasArea n ↔ ∃ D : ℕ, boundedSearch n D = true := by
  constructor
  · rintro ⟨u,v,w,hu,hv,hw,hr,hs⟩
    refine ⟨u.den * v.den * w.den, (boundedSearch_iff _ _).mpr
      ((boundedHeight_iff_rational _ _).mpr ⟨u,v,w,hu,hv,hw,hr,hs,_,
        Nat.mul_pos (Nat.mul_pos u.den_pos v.den_pos) w.den_pos, le_rfl, ?_, ?_, ?_⟩)⟩
    · exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
    · exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
    · exact dvd_mul_left _ _
  · rintro ⟨D,h⟩
    exact boundedHeight_area ((boundedSearch_iff _ _).mp h)

/-- Failure through d−1 paired with a witness at d proves minimality. -/
theorem bounded_threshold {n d : ℕ} (yes : boundedHeight n d)
    (no : boundedSearch n (d-1) = false) (D : ℕ) :
    boundedHeight n D ↔ d ≤ D := by
  constructor
  · rintro ⟨a,b,c,e,ha,hb,hc,he,hD,hr,hs⟩
    by_contra h
    have h' := (boundedSearch_iff n (d-1)).mpr
      ⟨a,b,c,e,ha,hb,hc,he,by omega,hr,hs⟩
    simp [no] at h'
  · intro h
    obtain ⟨a,b,c,e,ha,hb,hc,he,hd,hr,hs⟩ := yes
    exact ⟨a,b,c,e,ha,hb,hc,he,hd.trans h,hr,hs⟩

/-- For area 34 the smallest common denominator is 6. -/
theorem bounded_34 (D : ℕ) : boundedHeight 34 D ↔ 6 ≤ D := by
  apply bounded_threshold
  · exact ⟨17,144,145,6,by decide⟩
  · decide +kernel

/-- For area 65 the smallest common denominator is 6. -/
theorem bounded_65 (D : ℕ) : boundedHeight 65 D ↔ 6 ≤ D := by
  apply bounded_threshold
  · exact ⟨65,72,97,6,by decide⟩
  · decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
/-- For area 41 the smallest common denominator is 60. -/
theorem bounded_41 (D : ℕ) : boundedHeight 41 D ↔ 60 ≤ D := by
  apply bounded_threshold
  · exact ⟨369,800,881,60,by decide⟩
  · decide +kernel

end RiemannLab

namespace RiemannLab.Height

/-- The area of the integer triangle parametrized by u > v > 0. -/
def area (u v : ℕ) : ℕ := u * v * (u-v) * (u+v)

/-- For fixed u the minimum is at v = 1. This bounds u globally. -/
theorem parameter_bound {u v : ℕ} (hv : 0 < v) (h : v < u) :
    u^3 ≤ area u v + u := by
  unfold area
  zify [h.le] at *
  have hp : (0:ℤ) ≤ u^2 - v^2 - v - 1 := by
    nlinarith [mul_nonneg (show (0:ℤ) ≤ u-v-1 by omega)
      (show (0:ℤ) ≤ u+v+1 by omega)]
  have hx : (0:ℤ) ≤ u * (v-1) * (u^2-v^2-v-1) :=
    mul_nonneg (mul_nonneg (by omega) (by omega)) hp
  linarith

/-- Every admissible pair lies within a short interval of one endpoint. -/
theorem edge_bound {u v : ℕ} (h : v < u) :
    (3*u^3) * min v (u-v) ≤ 4 * area u v := by
  unfold area
  rcases le_total v (u-v) with he | he
  · rw [min_eq_left he]
    zify [h.le] at *
    have hp : (0:ℤ) ≤ u*v*(u-2*v)*(u+2*v) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by omega) (by omega)) (by omega)) (by omega)
    linarith
  · rw [min_eq_right he]
    zify [h.le] at *
    have hp : (0:ℤ) ≤ u*(u-v)*(2*v-u)*(2*v+3*u) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by omega) (by omega)) (by omega)) (by omega)
    linarith

/-- All area/denominator matches are in the two intervals searched by the sieve. -/
theorem in_scan {u v s d N D : ℕ} (hv : 0 < v) (h : v < u) (hs : s ≤ N)
    (hd : d ≤ D) (ha : area u v = s * d^2) :
    u^3 ≤ N*D^2 + u ∧
      (v ≤ 4*(N*D^2)/(3*u^3) ∨ u-v ≤ 4*(N*D^2)/(3*u^3)) := by
  have hb : area u v ≤ N*D^2 := by
    rw [ha]
    exact Nat.mul_le_mul hs (Nat.pow_le_pow_left hd 2)
  refine ⟨(parameter_bound hv h).trans (Nat.add_le_add_right hb _), ?_⟩
  apply min_le_iff.mp
  have hu : 0 < u := hv.trans h
  apply (Nat.le_div_iff_mul_le (by positivity : 0 < 3*u^3)).mpr
  rw [Nat.mul_comm]
  exact (edge_bound h).trans (Nat.mul_le_mul_left 4 hb)

/-- Every common factor of the integer numerators divides the common
denominator when the area is squarefree. -/
theorem factor_divides {g s d : ℕ} (hs : Squarefree s) (hd : 0 < d)
    (h : g^2 ∣ s * d^2) : g ∣ d := by
  have hsd : s * d^2 ≠ 0 := mul_ne_zero hs.ne_zero (by positivity)
  have hg2 : g^2 ≠ 0 := ne_zero_of_dvd_ne_zero hsd h
  have hg : g ≠ 0 := by rintro rfl; simp at hg2
  apply (Nat.factorization_le_iff_dvd hg hd.ne').mp
  intro p
  have hp := (Nat.factorization_le_iff_dvd hg2 hsd).mpr h p
  rw [Nat.factorization_mul hs.ne_zero (pow_ne_zero 2 hd.ne'), Nat.factorization_pow,
    Nat.factorization_pow, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply,
    smul_eq_mul, smul_eq_mul] at hp
  have hsp := hs.natFactorization_le_one p
  omega

/-- Replacing scaled Euclidean parameters by the primitive triangle
does not increase the common denominator. -/
theorem reduce_denominator {u v g s d : ℕ} (hs : Squarefree s) (hd : 0 < d)
    (hg : 0 < g) (ha : g^2 * area u v = s * d^2) :
    ∃ r : ℕ, 0 < r ∧ r ≤ d ∧ d = g*r ∧ area u v = s*r^2 := by
  obtain ⟨r, hr⟩ := factor_divides hs hd (show g^2 ∣ s*d^2 from ⟨_,ha.symm⟩)
  have hr0 : 0 < r := Nat.pos_of_ne_zero (by intro h; rw [h, mul_zero] at hr; omega)
  refine ⟨r, hr0, Nat.le_of_dvd hd ⟨g, by rw [hr, Nat.mul_comm]⟩, hr, ?_⟩
  apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < g^2)
  rw [ha, hr]
  ring

end RiemannLab.Height

namespace RiemannLab.Height

private theorem odd_leg {x y z : ℤ} (h : PythagoreanTriple x y z) (hx : 0 < x)
    (hy : 0 < y) (hz : 0 < z) (hg : Int.gcd x y = 1) (ho : x % 2 = 1) :
    ∃ u v : ℕ, 0 < v ∧ v < u ∧ Nat.Coprime u v ∧ u%2 ≠ v%2 ∧
      x*y = 2*(area u v : ℤ) := by
  obtain ⟨m,n,hm,hn,_,hco,hpa,hm0⟩ := h.coprime_classification' hg ho hz
  have hn0 : 0 < n := by
    by_contra! hn'
    have hh := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 2*m by omega) hn'
    omega
  have hnm : n < m := by
    by_contra! hnm
    nlinarith [mul_nonneg (sub_nonneg.mpr hnm) (show 0 ≤ n+m by omega)]
  lift m to ℕ using hm0
  lift n to ℕ using hn0.le
  have hlt : n < m := by omega
  refine ⟨m,n,by omega,hlt,?_,by omega,?_⟩
  · simpa [Nat.Coprime, Int.gcd] using hco
  · unfold area
    rw [hm, hn, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_sub hlt.le]
    ring

private theorem euclid {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hr : a^2 + b^2 = c^2) :
    ∃ u v g : ℕ, 0 < v ∧ v < u ∧ Nat.Coprime u v ∧ u%2 ≠ v%2 ∧
      0 < g ∧ a*b = 2*g^2*area u v := by
  have h : PythagoreanTriple a b c := by
    unfold PythagoreanTriple
    exact_mod_cast (by simpa only [sq] using hr : a*a + b*b = c*c)
  have hg0 : 0 < Int.gcd a b := by
    simp [Int.gcd, Nat.gcd_pos_of_pos_left _ ha]
  obtain ⟨g,x,y,hg,hxy,hax,hby⟩ := Int.exists_gcd_one' hg0
  have hg' : 0 < (g:ℤ) := by omega
  have hd := h.gcd_dvd
  rw [hax,hby,Int.gcd_mul_right,hxy,Int.natAbs_natCast,one_mul] at hd
  obtain ⟨z,hcz⟩ := hd
  rw [hax,hby,hcz,mul_comm x,mul_comm y] at h
  have ht := (PythagoreanTriple.mul_iff _ hg'.ne').mp h
  have hx : 0 < x := pos_of_mul_pos_left (hax ▸ (by omega : 0 < (a:ℤ))) hg'.le
  have hy : 0 < y := pos_of_mul_pos_left (hby ▸ (by omega : 0 < (b:ℤ))) hg'.le
  have hz : 0 < z := pos_of_mul_pos_right (hcz ▸ (by omega : 0 < (c:ℤ))) hg'.le
  have hprim : ∃ u v : ℕ, 0 < v ∧ v < u ∧ Nat.Coprime u v ∧ u%2 ≠ v%2 ∧
      x*y = 2*(area u v : ℤ) := by
    rcases ht.even_odd_of_coprime hxy with hpa|hpa
    · rw [mul_comm x]
      exact odd_leg ht.symm hy hx hz ((Int.gcd_comm _ _).trans hxy) hpa.2
    · exact odd_leg ht hx hy hz hxy hpa.1
  obtain ⟨u,v,hv,hu,hco,hpa,hprod⟩ := hprim
  refine ⟨u,v,g,hv,hu,hco,hpa,hg,?_⟩
  zify
  rw [hax,hby,mul_mul_mul_comm,hprod]
  ring

/-- The sieve window contains a solution precisely when some triangle
has a common denominator at most D, for each squarefree s ≤ N. -/
theorem window_iff {s N D : ℕ} (hs : Squarefree s) (hN : s ≤ N) :
    boundedHeight s D ↔
      ∃ u v r : ℕ, 0 < v ∧ v < u ∧ Nat.Coprime u v ∧ u%2 ≠ v%2 ∧
        0 < r ∧ r ≤ D ∧ u^3 ≤ N*D^2 + u ∧
        (v ≤ 4*(N*D^2)/(3*u^3) ∨ u-v ≤ 4*(N*D^2)/(3*u^3)) ∧
        area u v = s*r^2 := by
  constructor
  · rintro ⟨a,b,c,d,ha,hb,hc,hd,hD,ht,hp⟩
    obtain ⟨u,v,g,hv,hu,hco,hpa,hg,hg'⟩ := euclid ha hb hc ht
    have he : g^2 * area u v = s*d^2 := by linarith
    obtain ⟨r,hr,hrd,_,ha'⟩ := reduce_denominator hs hd hg he
    obtain ⟨hw,hv'⟩ := in_scan hv hu hN (hrd.trans hD) ha'
    exact ⟨u,v,r,hv,hu,hco,hpa,hr,hrd.trans hD,hw,hv',ha'⟩
  · rintro ⟨u,v,r,hv,hu,_,_,hr,hD,_,_,he⟩
    have hu0 : 0 < u := hv.trans hu
    have hsquare : v^2 < u^2 := Nat.pow_lt_pow_left hu (by decide)
    refine ⟨u^2-v^2,2*u*v,u^2+v^2,r,Nat.sub_pos_of_lt hsquare,by positivity,
      by positivity,hr,hD,?_,?_⟩
    · zify [hsquare.le]
      ring
    · rw [mul_assoc 2 s, ← he]
      unfold area
      zify [hsquare.le,hu.le]
      ring

/-- Extract an area equation with positive Euclidean parameters. -/
theorem of_bounded {s D : ℕ} (hs : Squarefree s) (h : RiemannLab.boundedHeight s D) :
    ∃ u v d : ℕ, 0 < v ∧ v < u ∧ 0 < d ∧ d ≤ D ∧ area u v = s*d^2 := by
  obtain ⟨u,v,d,hv,hu,_,_,hd,hD,_,_,he⟩ := (window_iff hs (le_refl s)).mp h
  exact ⟨u,v,d,hv,hu,hd,hD,he⟩

end RiemannLab.Height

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

/-!
# Finite sufficiency of Tunnell's test through 200

For every squarefree input in [1,200], the Lean kernel checks a triangle
certificate, or verifies failure of balance via the proven counting algorithm.
No general converse or analytic theorem is used.

The certificate lookup comes from small/small.csv. See small/build_small.py
for a search and the larger Euclid parameters from Mauro Fiorentini's table,
https://www.bitman.name/math/table/29. No external correctness is assumed.
-/

namespace RiemannLab
open Tunnell

private def lookup : ℕ → ℕ × ℕ × ℕ × ℕ
  | 5 => (9, 40, 41, 6)
  | 6 => (3, 4, 5, 1)
  | 7 => (175, 288, 337, 60)
  | 13 => (23400, 104329, 106921, 9690)
  | 14 => (16, 63, 65, 6)
  | 15 => (8, 15, 17, 2)
  | 21 => (7, 24, 25, 2)
  | 22 => (99, 4900, 4901, 105)
  | 23 => (279340175, 860959008, 905141617, 72306780)
  | 29 => (9801, 48029800, 48029801, 90090)
  | 30 => (5, 12, 13, 1)
  | 31 => (259200, 2553439, 2566561, 103320)
  | 34 => (17, 144, 145, 6)
  | 37 => (2744519400, 605164193929, 605170417321, 4737551070)
  | 38 => (722500, 1478979, 1646021, 118575)
  | 39 => (25, 312, 313, 10)
  | 41 => (369, 800, 881, 60)
  | 46 => (2783, 7056, 7585, 462)
  | 47 => (66669098675328, 206807355454175, 217287944875297, 12111037689240)
  | 53 => (2167115162604425289, 4339458828015711400, 4850493897329785961, 297855654284978790)
  | 55 => (11000, 13689, 17561, 1170)
  | 61 => (41319222568009, 247079532796200, 250510625883241, 9147755349330)
  | 62 => (1016754399, 1787598400, 2056525601, 121068780)
  | 65 => (65, 72, 97, 6)
  | 69 => (8303, 64896, 65425, 1976)
  | 70 => (28, 45, 53, 3)
  | 71 => (871200, 12945359, 12974641, 281820)
  | 77 => (39375, 15820288, 15820337, 63600)
  | 78 => (52, 675, 677, 15)
  | 79 => (687949225077919, 56429857458000000, 56434050774922081, 495683115837000)
  | 85 => (5929, 6120, 8521, 462)
  | 86 => (33124, 111843, 116645, 4641)
  | 87 => (6069128, 322389375, 322446497, 3353350)
  | 93 => (216600, 2079511, 2090761, 49210)
  | 94 => (14930496, 198868703, 199428385, 3974124)
  | 95 => (219640, 2082249, 2093801, 49062)
  | 101 => (355512032289477505000, 1983636403016747501961, 2015242462949760001961, 59085715926389725950)
  | 102 => (100, 2499, 2501, 35)
  | 103 => (20067393419819106676169083608175, 132621020196863562315713154320928, 134130664938047228374702001079697, 3594330884182957394223708580620)
  | 109 => (4313929, 9613800, 10537321, 436170)
  | 110 => (20, 99, 101, 3)
  | 111 => (888, 1225, 1513, 70)
  | 118 => (27647392252502500, 512729376742756899, 513474237010368101, 7750240619060775)
  | 119 => (7200, 20111, 21361, 780)
  | 127 => (737077523018416301657667425072979570175, 186922078080007964976015857504018246988288, 186923531308991520213350616180076637262337, 736495378234043911137389188146160344240)
  | 133 => (44872829575, 73641586392, 86236037017, 3524621430)
  | 134 => (59048028004, 4346532420003, 4346933487845, 30946159797)
  | 137 => (1896129, 21481600, 21565121, 385560)
  | 138 => (48, 575, 577, 10)
  | 141 => (96, 2303, 2305, 28)
  | 142 => (1613907572107424400, 24163111853494868639, 24216950098966011361, 370558339603112430)
  | 143 => (373956552, 10222644575, 10229482177, 115613670)
  | 145 => (441, 1160, 1241, 42)
  | 149 => (5463722889, 10549945000, 11880808361, 439806150)
  | 151 => (8258695200, 12087370159, 14639349841, 574934220)
  | 154 => (36, 77, 85, 3)
  | 157 => (147404045587456872091678693228041076315402559400, 169201022758527119195791148494627224037338539209, 224403517704336969924557513090674863160948472041, 8912332268928859588025535178967163570016480830)
  | 158 => (255672307359, 890456449600, 926434572641, 26841367980)
  | 159 => (758473352, 966119775, 1228278977, 48003410)
  | 161 => (207, 224, 305, 12)
  | 165 => (135, 352, 377, 12)
  | 166 => (29844404179628643, 37956281095343524, 48284238996030245, 1847158836039099)
  | 167 => (794500153071515378208, 13264275547700603190575, 13288048626437171422417, 177629677291221514380)
  | 173 => (175072567556953780393572422168134083759369, 11388207340680885712767338891498933966583400, 11389552969201600543101928087171460571651881, 75909946247628040203029119534348866602010)
  | 174 => (108, 725, 733, 15)
  | 181 => (7509450514593105000, 7956534775759786441, 10940671490772286441, 406267215244957950)
  | 182 => (12348, 117325, 117973, 1995)
  | 183 => (16293141516600, 318540716548681, 318957135928681, 3765688121910)
  | 190 => (19, 180, 181, 3)
  | 191 => (15612022246734581392193576107376159, 311605968616892651733376522100227200, 311996818759910472998178689881743841, 3568623927917636168751328944250920)
  | 194 => (4225, 13968, 14593, 390)
  | 197 => (413717117409693469499236618600, 3954573136447679135121631104969, 3976155246560604347409241506281, 64439689636898922846150369810)
  | 199 => (7627020108052236156064800, 194079924098630302529567599, 194229730921552615921952401, 1928529189133642599684180)
  | _ => (0, 0, 0, 0)

private def triangleOK (n : ℕ) : Bool :=
  let (a,b,c,d) := lookup n
  decide (0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ a^2 + b^2 = c^2 ∧ a*b = 2*n*d^2)

private theorem triangleOK_area {n : ℕ} (h : triangleOK n = true) : HasArea n := by
  unfold triangleOK at h
  obtain ⟨a,b,c,d,hw⟩ : ∃ a b c d, lookup n = (a,b,c,d) := by
    obtain ⟨a,b,c,d⟩ := lookup n
    exact ⟨a,b,c,d,rfl⟩
  rw [hw] at h
  have hv : 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ a^2 + b^2 = c^2 ∧ a*b = 2*n*d^2 :=
    of_decide_eq_true h
  obtain ⟨ha,hb,hc,hd,hr,hs⟩ := hv
  exact of_certificate n a b c d ha hb hc hd hr hs

/-- A one-sided sieve. Only necessity for a squarefree input is needed. -/
private def keep (n : ℕ) : Bool :=
  decide (0 < n ∧ n % 4 ≠ 0 ∧ n % 9 ≠ 0 ∧ n % 25 ≠ 0 ∧
    n % 49 ≠ 0 ∧ n % 121 ≠ 0 ∧ n % 169 ≠ 0)

private theorem keep_squarefree {n : ℕ} (hn : 0 < n) (h : Squarefree n) :
    keep n = true := by
  have hd (p : ℕ) (hp : p ≠ 1) : n % (p*p) ≠ 0 :=
    fun he => hp (Nat.isUnit_iff.mp (h p (Nat.dvd_of_mod_eq_zero he)))
  exact decide_eq_true ⟨hn, hd 2 (by decide), hd 3 (by decide), hd 5 (by decide),
    hd 7 (by decide), hd 11 (by decide), hd 13 (by decide)⟩

private def matchesCount (n : ℕ) : Bool :=
  if n % 2 = 0 then decide (fastCount 4 8 (n / 2) = 2 * fastCount 4 32 (n / 2))
  else decide (fastCount 2 8 n = 2 * fastCount 2 32 n)

private theorem count_of_balance {n : ℕ} (h : Tunnell.balanced n) :
    matchesCount n = true := by
  unfold Tunnell.balanced at h
  unfold matchesCount
  split
  · rw [ite_eq_left (by omega)] at h
    apply decide_eq_true
    rw [fastCount_eq 4 8 _ (by decide) (by decide),
        fastCount_eq 4 32 _ (by decide) (by decide), Int.natCast_ediv]
    exact h
  · rw [ite_eq_right (by omega)] at h
    apply decide_eq_true
    rw [fastCount_eq 2 8 _ (by decide) (by decide),
        fastCount_eq 2 32 _ (by decide) (by decide)]
    exact h

private def rowOK (n : ℕ) : Bool :=
  !keep n || triangleOK n || !matchesCount n

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem checked : (List.range 201).all rowOK = true := by
  decide +kernel

/-- Every positive squarefree input through 200 passing Tunnell's test
is the area of a rational right triangle. -/
theorem small_converse (n : ℕ) (hn : 0 < n) (hmax : n ≤ 200)
    (hs : Squarefree n) (hb : Tunnell.balanced n) : HasArea n := by
  have h := List.all_eq_true.mp checked n (List.mem_range.mpr (by omega))
  simp only [rowOK, keep_squarefree hn hs, count_of_balance hb, Bool.not_true,
    Bool.false_or, Bool.or_false] at h
  exact triangleOK_area h

end RiemannLab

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

#print axioms RiemannLab.scale_area
#print axioms RiemannLab.scale_iff
#print axioms RiemannLab.reduce_to_squarefree
#print axioms RiemannLab.of_certificate
#print axioms RiemannLab.area_five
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
#print axioms Tunnell.fastCount_eq
#print axioms Tunnell.pairs_card
#print axioms Tunnell.pairs_bound
#print axioms RiemannLab.boundedHeight_area
#print axioms RiemannLab.boundedSearch_iff
#print axioms RiemannLab.boundedHeight_iff_rational
#print axioms RiemannLab.hasArea_iff_search
#print axioms RiemannLab.bounded_threshold
#print axioms RiemannLab.bounded_34
#print axioms RiemannLab.bounded_65
#print axioms RiemannLab.bounded_41
#print axioms RiemannLab.Height.parameter_bound
#print axioms RiemannLab.Height.edge_bound
#print axioms RiemannLab.Height.in_scan
#print axioms RiemannLab.Height.factor_divides
#print axioms RiemannLab.Height.reduce_denominator
#print axioms RiemannLab.Height.window_iff
#print axioms RiemannLab.Height.of_bounded
#print axioms RiemannLab.Height.sum_bound
#print axioms RiemannLab.Height.prime_area
#print axioms RiemannLab.Height.larger_three_mod_four
#print axioms RiemannLab.Height.prime_bound
#print axioms RiemannLab.Height.equality_threshold
#print axioms RiemannLab.Height.beyond_every_cutoff
#print axioms RiemannLab.Height.twice_prime_bound
#print axioms RiemannLab.Height.realized_unbounded
#print axioms RiemannLab.same_counts_different_heights
#print axioms RiemannLab.no_height_predictor
#print axioms RiemannLab.small_converse
#print axioms RiemannLab.Height.progression
#print axioms RiemannLab.Height.sharp_family
#print axioms RiemannLab.Height.minimum_divisible
