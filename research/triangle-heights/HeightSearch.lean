module

public import TriangleGeometry
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Data.Rat.Lemmas

@[expose] public section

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

#print axioms RiemannLab.boundedHeight_area
#print axioms RiemannLab.boundedSearch_iff
#print axioms RiemannLab.bounded_threshold
#print axioms RiemannLab.bounded_34
#print axioms RiemannLab.bounded_41
#print axioms RiemannLab.bounded_65
#print axioms RiemannLab.boundedHeight_iff_rational
#print axioms RiemannLab.hasArea_iff_search
