module
public import HeightSearch
public import HeightBounds
public import Mathlib.NumberTheory.PythagoreanTriples

@[expose] public section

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

#print axioms RiemannLab.Height.window_iff
#print axioms RiemannLab.Height.of_bounded
