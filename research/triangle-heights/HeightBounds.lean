module
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Zify
public import Mathlib.Data.Nat.Squarefree

@[expose] public section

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
#print axioms RiemannLab.Height.reduce_denominator
#print axioms RiemannLab.Height.in_scan
