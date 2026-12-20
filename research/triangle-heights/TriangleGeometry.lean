module
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Data.Rat.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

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
#print axioms RiemannLab.reduce_to_squarefree
#print axioms RiemannLab.of_certificate
#print axioms RiemannLab.area_five
