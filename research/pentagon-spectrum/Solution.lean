module
public import Mathlib

@[expose] public section

/-!
# The pentagon eigenvalue in graphs of paired units

For primes p greater than five we classify membership of the smallest positive
pentagon Laplacian eigenvalue in the real spectrum of the step-three graph
on residues a with a and a+2 units modulo 3p. The operator has diagonal two.
All references to roots concern real roots of characteristic polynomials.
-/

namespace Pentagon

/-- The two shifted residues must both be units. -/
def ok {M : ℕ} (a : ZMod M) : Prop := IsUnit a ∧ IsUnit (a+2)

/-- An eigenvector for 2I − adjacency, extended by zero off the surviving residues. -/
def HasMode (M : ℕ) (x : ℝ) : Prop :=
  ∃ f : ZMod M → ℝ, (∀ a, ¬ ok a → f a = 0) ∧ (∃ a, f a ≠ 0) ∧
    ∀ a, ok a → f (a + 3) + f (a - 3) = (2 - x) * f a

/-- Dirichlet recurrence on indices from zero to p, with a second cut at j. -/
def CutMode (p j : ℕ) (x : ℝ) : Prop :=
  ∃ f : ℕ → ℝ, f 0 = 0 ∧ f j = 0 ∧ f p = 0 ∧ (∃ i < p, f i ≠ 0) ∧
    ∀ i, 0 < i → i < p → i ≠ j → f (i + 1) + f (i - 1) = (2 - x) * f i

/-- Index of the second excluded residue along the step-three cycle. -/
def cut (p : ℕ) : ℕ :=
  if p % 3 = 1 then (2*p-2)/3 else (p-2)/3

/-- The four qualifying residue classes modulo fifteen. -/
def classes (p : ℕ) : Prop := p % 15 = 1 ∨ p % 15 = 2 ∨ p % 15 = 13 ∨ p % 15 = 14

-- Adapted from the sieve-spectrum package. Distinct steps require only M > 6.
open scoped Classical

section MatrixBridge
variable {M : ℕ} [NeZero M]

/-- Real adjacency matrix on the admissible vertices, with steps of size three. -/
noncomputable def adj (M : ℕ) [NeZero M] :
    Matrix {a : ZMod M // ok a} {a : ZMod M // ok a} ℝ :=
  Matrix.of fun i j => if j.val = i.val - 3 ∨ j.val = i.val + 3 then 1 else 0

/-- The diagonal remains two even at vertices of degree less than two. -/
noncomputable def H (M : ℕ) [NeZero M] :
    Matrix {a : ZMod M // ok a} {a : ZMod M // ok a} ℝ :=
  (2 : ℝ) • (1 : Matrix _ _ ℝ) - adj M

theorem adj_symm : (adj M).IsSymm := by
  apply Matrix.IsSymm.ext
  intro i j
  have he : (i.val = j.val - 3 ∨ i.val = j.val + 3) ↔
      (j.val = i.val - 3 ∨ j.val = i.val + 3) := by
    rw [eq_sub_iff_add_eq, eq_sub_iff_add_eq]
    exact or_comm.trans (or_congr eq_comm eq_comm)
  simp only [adj, Matrix.of_apply, he]

theorem H_symm : (H M).IsSymm := by
  exact (Matrix.isSymm_one.smul (2 : ℝ)).sub adj_symm

omit [NeZero M] in
private theorem distinct_steps (hm6 : 6 < M) (a : ZMod M) : a - 3 ≠ a + 3 := by
  intro he
  have h6 : (6 : ZMod M) = 0 := by
    have h : a + 6 = a + 0 := by
      calc
        a + 6 = (a + 3) + 3 := by ring
        _ = a + 0 := by rw [← he, sub_add_cancel, add_zero]
    exact add_left_cancel h
  have hNat : ((6 : ℕ) : ZMod M) = 0 := by simpa using h6
  have hd : M ∣ (6 : ℕ) := (ZMod.natCast_eq_zero_iff 6 M).mp hNat
  exact (not_le.mpr hm6) (Nat.le_of_dvd (by decide) hd)

private theorem sum_restrict (v : ZMod M → ℝ) (hv : ∀ a, ¬ok a → v a = 0)
    (z : ZMod M) :
    (∑ j : {a : ZMod M // ok a}, if j.val = z then v j.val else 0) = v z := by
  by_cases hz : ok z
  · let i : {a : ZMod M // ok a} := ⟨z, hz⟩
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
    · exact ite_eq_left rfl
    · intro j _ hj
      exact ite_eq_right (fun he => hj (Subtype.ext he))
  · rw [hv _ hz]
    apply Finset.sum_eq_zero
    intro j _
    exact ite_eq_right (fun (he : j.val = z) => hz (he ▸ j.property))

/-- Multiplication by the matrix amounts to the difference equation after extension by zero. -/
theorem H_apply (hm6 : 6 < M) (v : ZMod M → ℝ) (hv : ∀ a, ¬ok a → v a = 0)
    (i : {a : ZMod M // ok a}) :
    Matrix.toLin' (H M) (fun j => v j.val) i =
      2 * v i.val - v (i.val - 3) - v (i.val + 3) := by
  have he : (adj M).mulVec (fun j => v j.val) i = v (i.val - 3) + v (i.val + 3) := by
    change (∑ j : {a : ZMod M // ok a}, adj M i j * v j.val) = _
    rw [← sum_restrict v hv (i.val - 3), ← sum_restrict v hv (i.val + 3),
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hm : j.val = i.val - 3
    · simp [adj, hm, distinct_steps hm6 i.val]
    · by_cases hp : j.val = i.val + 3
      · simp [adj, hp, (distinct_steps hm6 i.val).symm]
      · simp [adj, hm, hp]
  rw [Matrix.toLin'_apply, H, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    Pi.sub_apply, he, Pi.smul_apply, smul_eq_mul]
  ring

end MatrixBridge

/-- A real root of the restricted characteristic polynomial is equivalent to a
nonzero solution of the pointwise equations with zero boundary values. -/
theorem charpoly_iff (M : ℕ) [NeZero M] (h6 : 6 < M) (x : ℝ) :
    (H M).charpoly.eval x = 0 ↔ HasMode M x := by
  change (H M).charpoly.IsRoot x ↔ HasMode M x
  rw [← Matrix.charpoly_toLin', ← Module.End.hasEigenvalue_iff_isRoot_charpoly]
  constructor
  · intro hx
    obtain ⟨w, hw⟩ := hx.exists_hasEigenvector
    let v : ZMod M → ℝ := fun a => if ha : ok a then w ⟨a, ha⟩ else 0
    have hzero : ∀ a, ¬ok a → v a = 0 := by
      intro a ha
      simp [v, ha]
    have hres : (fun j : {a : ZMod M // ok a} => v j.val) = w := by
      funext j
      simp [v, j.property]
    obtain ⟨j, hj⟩ := Function.ne_iff.mp (Module.End.hasEigenvector_iff.mp hw).2
    refine ⟨v, hzero, ⟨j.val, ?_⟩, ?_⟩
    · have hjw : v j.val = w j := congrFun hres j
      rw [hjw]
      exact hj
    · intro a ha
      let i : {a : ZMod M // ok a} := ⟨a, ha⟩
      have hiw : v a = w i := congrFun hres i
      have hr := H_apply h6 v hzero i
      rw [hres, hw.apply_eq_smul] at hr
      have hu : 2 * v a - v (a - 3) - v (a + 3) = x * v a :=
        hr.symm.trans (congrArg (fun t : ℝ => x * t) hiw.symm)
      linear_combination -hu
  · rintro ⟨v, hzero, ⟨a, ha⟩, hv⟩
    let w : {a : ZMod M // ok a} → ℝ := fun j => v j.val
    refine Module.End.hasEigenvalue_of_hasEigenvector (x := w) ?_
    rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff]
    constructor
    · funext i
      apply (H_apply h6 v hzero i).trans
      change 2 * v i.val - v (i.val - 3) - v (i.val + 3) = x * v i.val
      linear_combination -hv i.val i.property
    · have hoka : ok a := by
        by_contra he
        exact ha (hzero a he)
      exact Function.ne_iff.mpr ⟨⟨a, hoka⟩, ha⟩

/-- Laplacian of the cycle with edges 01, 12, 23, 34 and 40. -/
noncomputable def cycleH : Matrix (Fin 5) (Fin 5) ℝ :=
  !![ 2, -1,  0,  0, -1;
     -1,  2, -1,  0,  0;
      0, -1,  2, -1,  0;
      0,  0, -1,  2, -1;
     -1,  0,  0, -1,  2]

private theorem cycle_vec :
    cycleH.charpoly.eval (3 - Real.goldenRatio) = 0 := by
  let g := Real.goldenRatio
  let v : Fin 5 → ℝ := ![2, g-1, -g, -g, g-1]
  change cycleH.charpoly.IsRoot (3 - g)
  rw [← Matrix.charpoly_toLin', ← Module.End.hasEigenvalue_iff_isRoot_charpoly]
  refine Module.End.hasEigenvalue_of_hasEigenvector (x := v) ?_
  rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff]
  constructor
  · funext i
    have hg : g^2 = g+1 := Real.goldenRatio_sq
    fin_cases i <;>
      norm_num [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_five, cycleH, v] <;>
      nlinarith
  · exact Function.ne_iff.mpr ⟨0, by norm_num [v]⟩

-- Every nonconstant eigenmode sums to zero. The five row equations then
-- imply the quadratic constraint at any nonzero coordinate.
private theorem cycle_constraint (x : ℝ) (hx : 0 < x) (h : cycleH.charpoly.eval x = 0) :
    x^2 - 5*x + 5 = 0 := by
  change cycleH.charpoly.IsRoot x at h
  rw [← Matrix.charpoly_toLin', ← Module.End.hasEigenvalue_iff_isRoot_charpoly] at h
  obtain ⟨v, hv⟩ := h.exists_hasEigenvector
  have eqn (i : Fin 5) := congrFun hv.apply_eq_smul i
  have a := eqn 0
  have b := eqn 1
  have c := eqn 2
  have d := eqn 3
  have e := eqn 4
  norm_num [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_five, cycleH] at a b c d e
  have hsum : v 0 + v 1 + v 2 + v 3 + v 4 = 0 := by
    apply (mul_eq_zero.mp (show x * (v 0 + v 1 + v 2 + v 3 + v 4) = 0 by
      linear_combination -a - b - c - d - e)).resolve_left (ne_of_gt hx)
  obtain ⟨i, hi⟩ := Function.ne_iff.mp (Module.End.hasEigenvector_iff.mp hv).2
  change v i ≠ 0 at hi
  have heq : (x^2 - 5*x + 5) * v i = 0 := by
    fin_cases i
    · change (x^2 - 5*x + 5) * v 0 = 0
      linear_combination hsum + (3 - x) * a + b + e
    · change (x^2 - 5*x + 5) * v 1 = 0
      linear_combination hsum + (3 - x) * b + c + a
    · change (x^2 - 5*x + 5) * v 2 = 0
      linear_combination hsum + (3 - x) * c + d + b
    · change (x^2 - 5*x + 5) * v 3 = 0
      linear_combination hsum + (3 - x) * d + e + c
    · change (x^2 - 5*x + 5) * v 4 = 0
      linear_combination hsum + (3 - x) * e + a + d
  exact (mul_eq_zero.mp heq).resolve_right hi

/-- The least strictly positive eigenvalue of the pentagon Laplacian. -/
theorem pentagon_min : 0 < 3 - Real.goldenRatio ∧
    cycleH.charpoly.eval (3 - Real.goldenRatio) = 0 ∧
    ∀ x : ℝ, 0 < x → cycleH.charpoly.eval x = 0 → 3 - Real.goldenRatio ≤ x := by
  refine ⟨by linarith [Real.goldenRatio_lt_two], cycle_vec, ?_⟩
  intro x hx h
  have he : (x - (3 - Real.goldenRatio)) * (x - (2 + Real.goldenRatio)) = 0 := by
    linear_combination cycle_constraint x hx h - Real.goldenRatio_sq
  rcases mul_eq_zero.mp he with h | h <;> linarith [Real.one_lt_goldenRatio]

theorem cut_intervals (p : ℕ) (h5 : 5 < p) : 0 < cut p ∧ cut p < p := by
  unfold cut
  split <;> omega

theorem residue_test (p : ℕ) (hp : p.Prime) (h5 : 5 < p) :
    (5 ∣ cut p ∨ 5 ∣ (p - cut p)) ↔ classes p := by
  have hn : ¬3 ∣ p := fun h => by
    rcases (Nat.dvd_prime hp).mp h with h' | h' <;> omega
  unfold classes cut
  split <;> omega

theorem unique_cut (p : ℕ) (hp : p.Prime) (h5 : 5 < p) :
    ¬(5 ∣ cut p ∧ 5 ∣ (p - cut p)) := by
  have hn : ¬5 ∣ p := fun h => by
    rcases (Nat.dvd_prime hp).mp h with h' | h' <;> omega
  have := cut_intervals p h5
  omega

theorem reference : 2 - 2 * Real.cos (2 * Real.pi / 5) = 3 - Real.goldenRatio := by
  rw [show 2 * Real.pi / 5 = 2 * (Real.pi / 5) by ring, Real.cos_two_mul, Real.cos_pi_div_five]
  unfold Real.goldenRatio
  nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)]

/-- Index the one viable residue class modulo three by steps of three.
The prime-coordinate origin is the first forbidden residue. -/
noncomputable def lane {p : ℕ} (e : ZMod (3*p) ≃+* ZMod 3 × ZMod p) (i : ℕ) :
    ZMod (3*p) := e.symm (2, 3 * (i : ZMod p))

theorem lane_next {p : ℕ} (e : ZMod (3*p) ≃+* ZMod 3 × ZMod p) (i : ℕ) :
    lane e (i+1) = lane e i + 3 := by
  apply e.injective
  simp only [lane, map_add, map_ofNat, RingEquiv.apply_symm_apply]
  apply Prod.ext
  · change (2 : ZMod 3) = 2 + 3
    decide
  · change (3 : ZMod p) * ↑(i+1) = 3 * ↑i + 3
    push_cast
    ring

theorem lane_prev {p : ℕ} (e : ZMod (3*p) ≃+* ZMod 3 × ZMod p)
    {i : ℕ} (h : 0 < i) : lane e (i-1) = lane e i - 3 := by
  rw [eq_sub_iff_add_eq, ← lane_next, Nat.sub_add_cancel h]

theorem lane_last {p : ℕ} (e : ZMod (3*p) ≃+* ZMod 3 × ZMod p) :
    lane e p = lane e 0 := by
  simp [lane]

theorem cut_mod_prime {p : ℕ} (hp : p.Prime) (h5 : 5 < p) :
    3 * (cut p : ZMod p) + 2 = 0 := by
  have hn : p % 3 ≠ 0 := by
    intro h
    have := hp.eq_one_or_self_of_dvd 3 (Nat.dvd_iff_mod_eq_zero.mpr h)
    omega
  have hd : p ∣ 3 * cut p + 2 := by
    unfold cut
    split
    · use 2
      omega
    · use 1
      omega
  simpa using (ZMod.natCast_eq_zero_iff _ _).mpr hd

theorem lane_ok {p : ℕ} [Fact p.Prime]
    (e : ZMod (3*p) ≃+* ZMod 3 × ZMod p) (a : ZMod (3*p)) :
    ok a ↔ (e a).1 = 2 ∧ (e a).2 ≠ 0 ∧ (e a).2 + 2 ≠ 0 := by
  have h : ∀ z : ZMod 3, z ≠ 0 ∧ z+2 ≠ 0 ↔ z = 2 := by decide
  unfold ok
  rw [← isUnit_map_iff e a, ← isUnit_map_iff e (a + 2), map_add, map_ofNat,
    Prod.isUnit_iff, Prod.isUnit_iff]
  change (IsUnit (e a).1 ∧ IsUnit (e a).2) ∧
      (IsUnit ((e a).1 + 2) ∧ IsUnit ((e a).2 + 2)) ↔ _
  simp only [isUnit_iff_ne_zero, ← h]
  tauto

theorem lane_good {p : ℕ} (hp : p.Prime) (h5 : 5 < p)
    (e : ZMod (3*p) ≃+* ZMod 3 × ZMod p) {i : ℕ} (hi : i < p) :
    ok (lane e i) ↔ 0 < i ∧ i ≠ cut p := by
  let : Fact p.Prime := ⟨hp⟩
  have h3 : (3 : ZMod p) ≠ 0 := by
    change ((3 : ℕ) : ZMod p) ≠ 0
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro h
    have := Nat.le_of_dvd (by decide : 0 < 3) h
    omega
  have hc : cut p < p := by unfold cut; split <;> omega
  have hl : 3 * (i : ZMod p) ≠ 0 ↔ 0 < i := by
    rw [mul_ne_zero_iff, and_iff_right h3, Ne, ZMod.natCast_eq_zero_iff]
    simp [Nat.dvd_iff_mod_eq_zero, Nat.mod_eq_of_lt hi, Nat.pos_iff_ne_zero]
  have hr : 3 * (i : ZMod p) + 2 = 0 ↔ i = cut p := by
    rw [← cut_mod_prime hp h5, add_left_inj, mul_right_inj' h3,
      ZMod.natCast_eq_natCast_iff, Nat.ModEq, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hc]
  rw [lane_ok e, lane, RingEquiv.apply_symm_apply]
  exact (and_iff_right rfl).trans (and_congr hl (not_congr hr))

/-- For prime p greater than five, the two excluded indices in the lane
are 0 and cut p. The endpoint p represents index 0 again. This gives an
exact equivalence of the eigenvalue equations, including the requirement
that a solution be nonzero. -/
theorem cut_equiv (p : ℕ) (hp : p.Prime) (h5 : 5 < p) (x : ℝ) :
    HasMode (3*p) x ↔ CutMode p (cut p) x := by
  let : Fact p.Prime := ⟨hp⟩
  have h3 : (3 : ZMod p) ≠ 0 := by
    change ((3 : ℕ) : ZMod p) ≠ 0
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro h
    have := Nat.le_of_dvd (by decide : 0 < 3) h
    omega
  have hcop : Nat.Coprime 3 p :=
    (Nat.coprime_primes (by decide : Nat.Prime 3) hp).mpr (by omega)
  let e := ZMod.chineseRemainder hcop
  let index := fun a : ZMod (3*p) => ((e a).2 / 3).val
  have hindex (a : ZMod (3*p)) : index a < p := ZMod.val_lt _
  have index_lane {i : ℕ} (hi : i < p) : index (lane e i) = i := by
    simp only [index, lane, RingEquiv.apply_symm_apply, mul_div_cancel_left₀ _ h3,
      ZMod.val_natCast_of_lt hi]
  have lane_index {a : ZMod (3*p)} (ha : (e a).1 = 2) : lane e (index a) = a := by
    apply e.injective
    simp only [lane, index, RingEquiv.apply_symm_apply, ZMod.natCast_zmod_val, mul_div_cancel₀ _ h3]
    exact Prod.ext ha.symm rfl
  constructor
  · rintro ⟨f, hf, ⟨a, hfa⟩, heq⟩
    have ha : ok a := by by_contra h; exact hfa (hf _ h)
    have h0 : f (lane e 0) = 0 := hf _ (by rw [lane_good hp h5 e hp.pos]; simp)
    have hc : cut p < p := by unfold cut; split <;> omega
    refine ⟨fun i => f (lane e i), h0, hf _ (by rw [lane_good hp h5 e hc]; simp),
      by dsimp only; rw [lane_last, h0], ⟨index a, hindex a, ?_⟩, ?_⟩
    · dsimp only
      rwa [lane_index ((lane_ok e a).mp ha).1]
    · intro i hi hip hcut
      dsimp only
      rw [lane_next, lane_prev e hi]
      exact heq _ ((lane_good hp h5 e hip).mpr ⟨hi, hcut⟩)
  · rintro ⟨f, h0, hc, hp0, ⟨i, hi, hfi⟩, heq⟩
    let g := fun a : ZMod (3*p) => if (e a).1 = 2 then f (index a) else 0
    have on_lane {k : ℕ} (hk : k ≤ p) : g (lane e k) = f k := by
      have less {j : ℕ} (hj : j < p) : g (lane e j) = f j := by
        unfold g
        rw [index_lane hj, ite_eq_left]
        simp only [lane, RingEquiv.apply_symm_apply]
      rcases hk.eq_or_lt with rfl | h
      · rw [lane_last, less hp.pos, h0, hp0]
      · exact less h
    refine ⟨g, ?_, ⟨lane e i, by rwa [on_lane hi.le]⟩, ?_⟩
    · intro a ha
      unfold g
      split
      next h =>
        have hbad : ¬(0 < index a ∧ index a ≠ cut p) := by
          rw [← lane_good hp h5 e (hindex a), lane_index h]
          exact ha
        rcases show index a = 0 ∨ index a = cut p by omega with h | h
        · rw [h, h0]
        · rw [h, hc]
      next => rfl
    · intro a ha
      have inv := lane_index ((lane_ok e a).mp ha).1
      have good := (lane_good hp h5 e (hindex a)).mp (inv.symm ▸ ha)
      have hip := hindex a
      have hh := heq (index a) good.1 hip good.2
      rw [← on_lane (show index a + 1 ≤ p by omega),
        ← on_lane (show index a - 1 ≤ p by omega), ← on_lane hip.le,
        lane_next, lane_prev e good.1, inv] at hh
      exact hh

/-- Reduction modulo five forbids four consecutive survivors at step three. -/
theorem cap_five {M : ℕ} (h5 : 5 ∣ M) (a : ZMod M) :
    ¬ (ok a ∧ ok (a+3) ∧ ok (a+3+3) ∧ ok (a+3+3+3)) := by
  have local_cap : ∀ b : ZMod 5, ¬ (ok b ∧ ok (b+3) ∧ ok (b+3+3) ∧ ok (b+3+3+3)) := by
    unfold ok
    decide
  let r := ZMod.castHom h5 (ZMod 5)
  have reduce {b : ZMod M} (hb : ok b) : ok (r b) := by
    refine ⟨hb.1.map r, ?_⟩
    simpa only [map_add, map_ofNat] using hb.2.map r
  rintro ⟨ha, hb, hc, hd⟩
  apply local_cap (r a)
  refine ⟨reduce ha, ?_, ?_, ?_⟩
  · simpa only [map_add, map_ofNat] using reduce hb
  · simpa only [map_add, map_ofNat] using reduce hc
  · simpa only [map_add, map_ofNat] using reduce hd

/-- A nonzero amplitude following a zero would force four successive
nonzero amplitudes. The local obstruction therefore rules out both
pentagonal modes, without any assumption of divisibility by three. -/
theorem five_excludes_aux (M : ℕ) (h5 : 5 ∣ M) (x s : ℝ)
    (hs : s * s = 1) (hx : (2-x) * (2-x) = 1 + s * (2-x)) : ¬ HasMode M x := by
  let c := 2-x
  have hc : c * c = 1 + s * c := hx
  have hn : c ≠ 0 := by intro h; rw [h] at hc; norm_num at hc
  have hsn : s ≠ 0 := by intro h; rw [h] at hs; norm_num at hs
  rintro ⟨f, hf, ⟨a, ha⟩, hrec⟩
  have good (b : ZMod M) (hb : f b ≠ 0) : ok b := by
    by_contra h
    exact hb (hf _ h)
  change ∀ b, ok b → f (b + 3) + f (b - 3) = c * f b at hrec
  have prev (b : ZMod M) (hb : f b ≠ 0) : f (b - 3) ≠ 0 := by
    intro hz
    have h1 := hrec b (good b hb)
    rw [hz, add_zero] at h1
    have h1n : f (b+3) ≠ 0 := h1 ▸ mul_ne_zero hn hb
    have h2 := hrec _ (good _ h1n)
    rw [add_sub_cancel_right, h1, ← mul_assoc, hc, add_mul, one_mul] at h2
    have h2' : f (b+3+3) = s * c * f b := by linarith
    have h2n : f (b+3+3) ≠ 0 := by rw [h2']; exact mul_ne_zero (mul_ne_zero hsn hn) hb
    have h3 := hrec _ (good _ h2n)
    rw [add_sub_cancel_right, h1, h2'] at h3
    have h3' : f (b+3+3+3) = s * f b := by
      linear_combination h3 + s * f b * hc + c * f b * hs
    have h3n : f (b+3+3+3) ≠ 0 := by rw [h3']; exact mul_ne_zero hsn hb
    exact cap_five h5 b ⟨good _ hb, good _ h1n, good _ h2n, good _ h3n⟩
  have h1 := prev _ ha
  have h2 := prev _ h1
  have h3 := prev _ h2
  apply cap_five h5 (a-3-3-3)
  simp only [sub_add_cancel]
  exact ⟨good _ h3, good _ h2, good _ h1, good _ ha⟩

theorem five_excludes (M : ℕ) (h5 : 5 ∣ M) [NeZero M] :
    ¬ HasMode M (3 - Real.goldenRatio) := by
  apply five_excludes_aux M h5 _ (-1) (by norm_num)
  linear_combination Real.goldenRatio_sq

theorem five_excludes_companion (M : ℕ) (h5 : 5 ∣ M) [NeZero M] :
    ¬ HasMode M (2 - Real.goldenRatio) := by
  apply five_excludes_aux M h5 _ 1 (by norm_num)
  linear_combination Real.goldenRatio_sq

/-- The path recurrence with a zero boundary value and unit first value. -/
noncomputable def wave (c : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | n+2 => c * wave c (n+1) - wave c n

theorem wave_step (c : ℝ) {i : ℕ} (hi : 0 < i) :
    wave c (i+1) + wave c (i-1) = c * wave c i := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  rw [wave, Nat.succ_sub_one, sub_add_cancel]

/-- Every solution vanishing at the left endpoint is a multiple of the same wave. -/
theorem path_unique (c : ℝ) (N : ℕ) (f : ℕ → ℝ) (h0 : f 0 = 0)
    (h : ∀ i, 0 < i → i < N → f (i+1) + f (i-1) = c * f i) :
    ∀ i ≤ N, f i = wave c i * f 1 := by
  intro i
  induction i using Nat.twoStepInduction with
  | zero => simp [h0, wave]
  | one => simp [wave]
  | more n hn hn1 =>
    intro hi
    have he := h (n+1) (by omega) (by omega)
    rw [Nat.add_sub_cancel, hn (by omega), hn1 (by omega)] at he
    rw [wave, sub_mul, mul_assoc]
    exact eq_sub_iff_add_eq.mpr he

/-- For either golden coefficient, zeros recur precisely at the multiples of five.
The sign parameter distinguishes the periodic and antiperiodic waves. -/
theorem wave_five (c s : ℝ) (hs : s * s = 1) (hc : c * c = 1 + s * c) (n : ℕ) :
    wave c n = 0 ↔ 5 ∣ n := by
  have hs0 : s ≠ 0 := by intro h; simp [h] at hs
  have hc0 : c ≠ 0 := by intro h; simp [h] at hc
  have w2 : wave c 2 = c := by simp [wave]
  have w3 : wave c 3 = s * c := by
    rw [wave, w2, wave, hc]; ring
  have w4 : wave c 4 = s := by
    rw [wave, w3, w2, mul_left_comm, hc, mul_add, ← mul_assoc s s, hs]; ring
  have w5 : wave c 5 = 0 := by rw [wave, w4, w3]; ring
  have w6 : wave c 6 = -s := by rw [wave, w5, w4]; ring
  have shift (i : ℕ) : wave c (i+5) = wave c i * (-s) := by
    have h := path_unique c i (fun k => wave c (k+5)) w5 (by
      intro k hk _
      rw [show k+1+5 = k+5+1 by omega, show k-1+5 = k+5-1 by omega]
      exact wave_step c (by omega)) i le_rfl
    change wave c (i+5) = wave c i * wave c 6 at h
    rwa [w6] at h
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h : n < 5
    · interval_cases n
      · rw [wave]; simp
      · rw [wave]; norm_num
      · rw [w2]; norm_num [hc0]
      · rw [w3]; norm_num [hs0,hc0]
      · rw [w4]; norm_num [hs0]
    · have he : wave c n = wave c (n-5) * (-s) := by
        simpa only [Nat.sub_add_cancel (show 5 ≤ n by omega)] using shift (n-5)
      have hind : wave c (n-5) = 0 ↔ 5 ∣ (n-5) := ih (n-5) (by omega)
      rw [he, mul_eq_zero, hind, neg_eq_zero]
      simp only [hs0, or_false]
      omega

/-- A zero at each endpoint forces the entire solution to vanish unless the
endpoint separation is a multiple of five. -/
theorem path_vanish (c : ℝ) (hw : ∀ i, wave c i = 0 ↔ 5 ∣ i)
    (N : ℕ) (hn : ¬ 5 ∣ N) (f : ℕ → ℝ) (h0 : f 0 = 0) (he : f N = 0)
    (h : ∀ i, 0 < i → i < N → f (i+1) + f (i-1) = c * f i) :
    ∀ i ≤ N, f i = 0 := by
  have hu := path_unique c N f h0 h
  rw [hu N le_rfl] at he
  have hz : f 1 = 0 := (mul_eq_zero.mp he).resolve_left (mt (hw N).mp hn)
  intro i hi
  rw [hu i hi, hz, mul_zero]

/-- The two paths are independent. A nonzero solution on either one can
be extended by zero through the cut. -/
theorem cut_of_wave (p j : ℕ) (hj : 0 < j) (hle : j < p) (x : ℝ)
    (hw : ∀ i, wave (2 - x) i = 0 ↔ 5 ∣ i) :
    CutMode p j x ↔ 5 ∣ j ∨ 5 ∣ (p - j) := by
  constructor
  · rintro ⟨f, h0, hcut, hend, ⟨i, hi, hf⟩, hrec⟩
    by_contra! h
    apply hf
    by_cases hleft : i ≤ j
    · exact path_vanish (2-x) hw j h.1 f h0 hcut
        (fun k hk hk' => hrec k hk (by omega) (by omega)) i hleft
    · have hs := path_vanish (2-x) hw (p-j) h.2 (fun k => f (j+k))
        (by simpa using hcut) (by simpa only [Nat.add_sub_of_le hle.le] using hend)
        (by
          intro k hk hk'
          rw [← Nat.add_assoc, ← Nat.add_sub_assoc (show 1 ≤ k by omega)]
          exact hrec (j+k) (by omega) (by omega) (by omega))
        (i-j) (by omega)
      simpa only [Nat.add_sub_of_le (show j ≤ i by omega)] using hs
  · rintro (hd|hd)
    · refine ⟨fun i => wave (2-x) (j-i), ?_, ?_, ?_, ?_, ?_⟩
      · simpa using (hw j).mpr hd
      · simp [wave]
      · simp [Nat.sub_eq_zero_of_le hle.le, wave]
      · refine ⟨j-1, by omega, ?_⟩
        dsimp only
        rw [show j-(j-1) = 1 by omega, wave]
        exact one_ne_zero
      · intro i h1 _ hij
        dsimp only
        by_cases hi : i < j
        · rw [show j-(i+1) = (j-i)-1 by omega, show j-(i-1) = j-i+1 by omega, add_comm]
          exact wave_step (2-x) (by omega)
        · rw [show j-(i+1) = 0 by omega, show j-(i-1) = 0 by omega,
              show j-i = 0 by omega, wave, mul_zero, add_zero]
    · refine ⟨fun i => wave (2-x) (i-j), ?_, ?_, (hw _).mpr hd, ?_, ?_⟩
      · simp [wave]
      · simp [wave]
      · refine ⟨j+1, by omega, ?_⟩
        dsimp only
        rw [show j+1-j = 1 by omega, wave]
        exact one_ne_zero
      · intro i _ _ hij
        dsimp only
        by_cases hi : j < i
        · rw [show i+1-j = i-j+1 by omega, show i-1-j = (i-j)-1 by omega]
          exact wave_step (2-x) (by omega)
        · rw [show i+1-j = 0 by omega, show i-1-j = 0 by omega,
              show i-j = 0 by omega, wave, mul_zero, add_zero]

/-- The pentagon's smallest positive Laplacian eigenvalue occurs precisely
when one of the two boundary separations is divisible by five. -/
theorem cut_golden (p j : ℕ) (hj : 0 < j) (hle : j < p) :
    CutMode p j (3 - Real.goldenRatio) ↔ 5 ∣ j ∨ 5 ∣ (p - j) := by
  apply cut_of_wave p j hj hle
  apply wave_five _ (-1) (by norm_num)
  linear_combination Real.goldenRatio_sq

/-- The companion value has the same occurrence criterion. -/
theorem cut_companion (p j : ℕ) (hj : 0 < j) (hle : j < p) :
    CutMode p j (2 - Real.goldenRatio) ↔ 5 ∣ j ∨ 5 ∣ (p - j) := by
  apply cut_of_wave p j hj hle
  apply wave_five _ 1 (by norm_num)
  linear_combination Real.goldenRatio_sq



/-- If at most one of the paths resonates, a single amplitude determines
the solution throughout the cut interval. -/
theorem cut_amplitude (p j : ℕ) (hj : 0 < j) (hle : j < p)
    (hd : ¬ (5 ∣ j ∧ 5 ∣ (p-j))) (c : ℝ)
    (hw : ∀ i, wave c i = 0 ↔ 5 ∣ i)
    (f : ℕ → ℝ) (f0 : f 0 = 0) (fj : f j = 0) (fp : f p = 0)
    (rf : ∀ i, 0 < i → i < p → i ≠ j → f (i + 1) + f (i - 1) = c * f i) :
    ∀ i < p, f i = (if 5 ∣ j then (if i ≤ j then wave c i else 0) else wave c (i-j)) *
      f (if 5 ∣ j then 1 else j+1) := by
  have leftRec (k : ℕ) (hk : 0 < k) (hk' : k < j) :
      f (k+1) + f (k-1) = c * f k := rf k hk (by omega) (by omega)
  have rightRec (k : ℕ) (hk : 0 < k) (hk' : k < p-j) :
      f (j+(k+1)) + f (j+(k-1)) = c * f (j+k) := by
    rw [← Nat.add_assoc, ← Nat.add_sub_assoc (show 1 ≤ k by omega)]
    exact rf (j+k) (by omega) (by omega) (by omega)
  intro i hi
  by_cases h : 5 ∣ j
  · rw [ite_eq_left h, ite_eq_left h]
    by_cases hleft : i ≤ j
    · rw [ite_eq_left hleft]
      exact path_unique c j f f0 leftRec i hleft
    · rw [ite_eq_right hleft, zero_mul]
      have hz := path_vanish c hw (p-j) (fun d => hd ⟨h,d⟩) (fun k => f (j+k))
        (by simpa using fj) (by simpa only [Nat.add_sub_of_le hle.le] using fp)
        rightRec (i-j) (by omega)
      simpa only [Nat.add_sub_of_le (show j ≤ i by omega)] using hz
  · rw [ite_eq_right h, ite_eq_right h]
    by_cases hleft : i ≤ j
    · rw [Nat.sub_eq_zero_of_le hleft, wave, zero_mul]
      exact path_vanish c hw j h f f0 fj leftRec i hleft
    · have hz := path_unique c (p-j) (fun k => f (j+k))
        (by simpa using fj) rightRec (i-j) (by omega)
      simpa only [Nat.add_sub_of_le (show j ≤ i by omega)] using hz

/-- Under the non-overlap hypothesis, every pentagon mode on the cut
interval is a scalar multiple of any nonzero such mode. -/
theorem cut_golden_unique (p j : ℕ) (hj : 0 < j) (hle : j < p)
    (hd : ¬ (5 ∣ j ∧ 5 ∣ (p-j))) (f g : ℕ → ℝ)
    (f0 : f 0 = 0) (fj : f j = 0) (fp : f p = 0) (hf : ∃ i < p, f i ≠ 0)
    (rf : ∀ i, 0 < i → i < p → i ≠ j →
      f (i + 1) + f (i - 1) = (2 - (3 - Real.goldenRatio)) * f i)
    (g0 : g 0 = 0) (gj : g j = 0) (gp : g p = 0)
    (rg : ∀ i, 0 < i → i < p → i ≠ j →
      g (i + 1) + g (i - 1) = (2 - (3 - Real.goldenRatio)) * g i) :
    ∃ t : ℝ, ∀ i < p, g i = t * f i := by
  have hw := wave_five (2 - (3 - Real.goldenRatio)) (-1) (by norm_num)
    (by linear_combination Real.goldenRatio_sq)
  have F := cut_amplitude p j hj hle hd _ hw f f0 fj fp rf
  have G := cut_amplitude p j hj hle hd _ hw g g0 gj gp rg
  obtain ⟨k, hk, hfk⟩ := hf
  have hn : f (if 5 ∣ j then 1 else j+1) ≠ 0 := by
    intro h
    apply hfk
    rw [F k hk, h, mul_zero]
  refine ⟨g (if 5 ∣ j then 1 else j+1) / f (if 5 ∣ j then 1 else j+1), ?_⟩
  intro i hi
  rw [G i hi, F i hi, mul_left_comm, div_mul_cancel₀ _ hn]

/-- Any two golden modes on the actual residue graph are proportional if
the first is nonzero. Values off the surviving vertices are set to zero. -/
theorem mode_unique (p : ℕ) (hp : p.Prime) (h5 : 5 < p)
    (f g : ZMod (3*p) → ℝ)
    (f0 : ∀ a, ¬ ok a → f a = 0) (hf : ∃ a, f a ≠ 0)
    (rf : ∀ a, ok a → f (a + 3) + f (a - 3) = (2 - (3 - Real.goldenRatio)) * f a)
    (g0 : ∀ a, ¬ ok a → g a = 0)
    (rg : ∀ a, ok a → g (a + 3) + g (a - 3) = (2 - (3 - Real.goldenRatio)) * g a) :
    ∃ t : ℝ, ∀ a, g a = t * f a := by
  let : Fact p.Prime := ⟨hp⟩
  have h3 : (3 : ZMod p) ≠ 0 := by
    change ((3 : ℕ) : ZMod p) ≠ 0
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro h
    have := Nat.le_of_dvd (by decide : 0 < 3) h
    omega
  have hcop : Nat.Coprime 3 p :=
    (Nat.coprime_primes (by decide : Nat.Prime 3) hp).mpr (by omega)
  let e := ZMod.chineseRemainder hcop
  have cover (a : ZMod (3*p)) (ha : ok a) : ∃ i < p, lane e i = a := by
    refine ⟨((e a).2 / 3).val, ZMod.val_lt _, ?_⟩
    apply e.injective
    simp only [lane, RingEquiv.apply_symm_apply, ZMod.natCast_zmod_val, mul_div_cancel₀ _ h3]
    exact Prod.ext ((lane_ok e a).mp ha).1.symm rfl
  obtain ⟨hj, hjp⟩ := cut_intervals p h5
  have hz : ¬ok (lane e 0) := by rw [lane_good hp h5 e hp.pos]; simp
  have hcut : ¬ok (lane e (cut p)) := by rw [lane_good hp h5 e hjp]; simp
  have nonzero : ∃ i < p, f (lane e i) ≠ 0 := by
    obtain ⟨a, ha⟩ := hf
    have h : ok a := by by_contra h; exact ha (f0 _ h)
    obtain ⟨i, hi, rfl⟩ := cover a h
    exact ⟨i, hi, ha⟩
  have restrict (u : ZMod (3*p) → ℝ)
      (r : ∀ a, ok a → u (a+3) + u (a-3) = (2 - (3 - Real.goldenRatio)) * u a)
      (i : ℕ) (hi : 0 < i) (hip : i < p) (hic : i ≠ cut p) :
      u (lane e (i+1)) + u (lane e (i-1)) =
        (2 - (3 - Real.goldenRatio)) * u (lane e i) := by
    rw [lane_next, lane_prev e hi]
    exact r _ ((lane_good hp h5 e hip).mpr ⟨hi, hic⟩)
  have hend : ¬ok (lane e p) := by rwa [lane_last]
  obtain ⟨t, ht⟩ := cut_golden_unique p (cut p) hj hjp (unique_cut p hp h5)
    (fun i => f (lane e i)) (fun i => g (lane e i))
    (f0 _ hz) (f0 _ hcut) (f0 _ hend) nonzero (restrict _ rf)
    (g0 _ hz) (g0 _ hcut) (g0 _ hend) (restrict _ rg)
  refine ⟨t, fun a => ?_⟩
  by_cases ha : ok a
  · obtain ⟨i, hi, rfl⟩ := cover a ha
    exact ht i hi
  · rw [g0 a ha, f0 a ha, mul_zero]


/-- At modulus 3p, the least positive pentagon eigenvalue occurs precisely in
the four stated prime classes. The matrix acts on all surviving residues. -/
theorem golden_iff (p : ℕ) [NeZero p] (hp : p.Prime) (h5 : 5 < p) :
    (H (3*p)).charpoly.eval (3 - Real.goldenRatio) = 0 ↔ classes p := by
  obtain ⟨hpos,hlt⟩ := cut_intervals p h5
  rw [charpoly_iff (3*p) (by omega), cut_equiv p hp h5,
      cut_golden p (cut p) hpos hlt, residue_test p hp h5]

/-- The other distinguished value occurs in precisely the same classes. -/
theorem companion_iff (p : ℕ) [NeZero p] (hp : p.Prime) (h5 : 5 < p) :
    (H (3*p)).charpoly.eval (2 - Real.goldenRatio) = 0 ↔ classes p := by
  obtain ⟨hpos,hlt⟩ := cut_intervals p h5
  rw [charpoly_iff (3*p) (by omega), cut_equiv p hp h5,
      cut_companion p (cut p) hpos hlt, residue_test p hp h5]

/-- Any modulus greater than six containing the prime five excludes both
values, regardless of its other prime divisors. -/
theorem excluded (M : ℕ) [NeZero M] (h6 : 6 < M) (h5 : 5 ∣ M) :
    (H M).charpoly.eval (3 - Real.goldenRatio) ≠ 0 ∧
    (H M).charpoly.eval (2 - Real.goldenRatio) ≠ 0 := by
  simp only [Ne, charpoly_iff M h6]
  exact ⟨five_excludes M h5, five_excludes_companion M h5⟩

/-- Two graphs used in the listening experiment. -/
theorem listening_pair :
    (H 39).charpoly.eval (3 - Real.goldenRatio) = 0 ∧
    (H 195).charpoly.eval (3 - Real.goldenRatio) ≠ 0 := by
  constructor
  · exact (golden_iff 13 (by decide) (by decide)).mpr (by unfold classes; decide)
  · exact (excluded 195 (by decide) (by decide)).1

end Pentagon

#print axioms Pentagon.pentagon_min
#print axioms Pentagon.reference
#print axioms Pentagon.charpoly_iff
#print axioms Pentagon.cut_equiv
#print axioms Pentagon.golden_iff
#print axioms Pentagon.companion_iff
#print axioms Pentagon.excluded
#print axioms Pentagon.listening_pair
#print axioms Pentagon.mode_unique
