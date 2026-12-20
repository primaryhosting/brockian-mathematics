module
public import Mathlib
@[expose] public section

/-!
# One, three or five eigenvalues in a finite residue graph

Use only the residues a for which a and a+2 are units. Join residues
differing by three in either direction. H is twice the identity minus
this adjacency matrix. All statements about roots use the real numbers.
-/
namespace Wheel

variable {M : ℕ} [NeZero M]

/-- Both entries of the translated pair are units in the residue ring. -/
def ok (a : ZMod M) : Prop := IsUnit a ∧ IsUnit (a+2)

/-- A maximal consecutive run of exactly two vertices starts here. -/
def pair (a : ZMod M) : Prop := ok a ∧ ok (a+3) ∧ ¬ok (a-3) ∧ ¬ok (a+6)

/-- A nonzero eigenfunction extended by zero at discarded residues. -/
def eig (M : ℕ) [NeZero M] (x : ℝ) : Prop :=
  ∃ v : ZMod M → ℝ, (∃ a, v a ≠ 0) ∧ (∀ a, ¬ok a → v a = 0) ∧
    ∀ a, ok a → 2*v a - v (a-3) - v (a+3) = x * v a

omit [NeZero M] in
private theorem ok_reduce {d : ℕ} [NeZero d] (h : d ∣ M) {a : ZMod M} (ha : ok a) :
    ok (ZMod.castHom h (ZMod d) a) := by
  refine ⟨ha.1.map (ZMod.castHom h (ZMod d)), ?_⟩
  simpa only [map_add, map_ofNat] using ha.2.map (ZMod.castHom h (ZMod d))

omit [NeZero M] in
theorem cap (h15 : 15 ∣ M) (a : ZMod M) :
    ¬(ok a ∧ ok (a+3) ∧ ok (a+6) ∧ ok (a+9)) := by
  have h5 : 5 ∣ M := dvd_trans (by decide : 5 ∣ 15) h15
  have local_cap : ∀ b : ZMod 5, ¬(ok b ∧ ok (b+3) ∧ ok (b+6) ∧ ok (b+9)) := by
    unfold ok
    decide
  rintro ⟨ha, hb, hc, hd⟩
  apply local_cap (ZMod.castHom h5 (ZMod 5) a)
  refine ⟨ok_reduce h5 ha, ?_, ?_, ?_⟩
  · simpa only [map_add, map_ofNat] using ok_reduce h5 hb
  · simpa only [map_add, map_ofNat] using ok_reduce h5 hc
  · simpa only [map_add, map_ofNat] using ok_reduce h5 hd

omit [NeZero M] in
theorem no_edge (he : Even M) (a : ZMod M) (ha : ok a) : ¬ok (a+3) := by
  have h2 : 2 ∣ M := he.two_dvd
  have local_obstruction : ∀ b : ZMod 2, ok b → ¬ok (b+3) := by
    simp only [ok, isUnit_iff_ne_zero]
    decide
  intro hb
  apply local_obstruction _ (ok_reduce h2 ha)
  simpa only [map_add, map_ofNat] using ok_reduce h2 hb

omit [NeZero M] in
private theorem ok_neg_one : ok (-1 : ZMod M) := by
  refine ⟨isUnit_one.neg, ?_⟩
  rw [show (-1 : ZMod M) + 2 = 1 by ring]
  exact isUnit_one

omit [NeZero M] in
theorem isolated (he : Even M) : ∃ a : ZMod M, ok a ∧ ¬ok (a-3) ∧ ¬ok (a+3) := by
  refine ⟨-1, ok_neg_one, ?_, no_edge he _ ok_neg_one⟩
  intro h
  apply no_edge he _ h
  rw [sub_add_cancel]
  exact ok_neg_one

theorem triple (h15 : 15 ∣ M) (ho : Odd M) :
    ∃ a : ZMod M, ok a ∧ ok (a+3) ∧ ok (a+6) ∧ ¬ok (a-3) ∧ ¬ok (a+9) := by
  have h2 : IsUnit (2 : ZMod M) := by
    simpa using (ZMod.isUnit_iff_coprime 2 M).2 (Nat.coprime_two_left.mpr ho)
  have h4 : IsUnit (4 : ZMod M) := by
    rw [show (4 : ZMod M) = 2 ^ 2 by ring]
    exact h2.pow 2
  let a : ZMod M := -4
  have ha : ok a := by
    refine ⟨h4.neg, ?_⟩
    rw [show a + 2 = -2 by unfold a; ring]
    exact h2.neg
  have hb : ok (a+3) := by
    rw [show a + 3 = -1 by unfold a; ring]
    exact ok_neg_one
  have hc : ok (a+6) := by
    rw [show a + 6 = 2 by unfold a; ring]
    refine ⟨h2, ?_⟩
    rw [show (2 : ZMod M) + 2 = 4 by ring]
    exact h4
  refine ⟨a, ha, hb, hc, ?_, fun hd => cap h15 a ⟨ha, hb, hc, hd⟩⟩
  intro h
  apply cap h15 (a-3)
  rw [sub_add_cancel, show a-3+6 = a+3 by ring, show a-3+9 = a+6 by ring]
  exact ⟨h, ha, hb, hc⟩

private def good {p : ℕ} (x : ZMod p) : Prop := x ≠ 0 ∧ x + 2 ≠ 0

-- All prime powers in M are handled by testing only their underlying primes.
private theorem local_unit (x : ZMod M) :
    IsUnit x ↔ ∀ p : ℕ, p.Prime → ∀ h : p ∣ M, ZMod.castHom h (ZMod p) x ≠ 0 := by
  rw [← ZMod.natCast_zmod_val x, ZMod.isUnit_iff_coprime]
  simp only [map_natCast, ne_eq, ZMod.natCast_eq_zero_iff]
  constructor
  · exact fun hc p hp hm hx => (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p, hp, hx, hm⟩) hc
  · exact fun h => Nat.coprime_of_dvd fun p hp hx hm => h p hp hm hx

private theorem local_ok (x : ZMod M) :
    ok x ↔ ∀ p : ℕ, p.Prime → ∀ h : p ∣ M, good (ZMod.castHom h (ZMod p) x) := by
  simp only [ok, local_unit, good, map_add, map_ofNat]
  exact ⟨fun ⟨ha, hb⟩ p hp h => ⟨ha p hp h, hb p hp h⟩,
    fun hg => ⟨fun p hp h => (hg p hp h).1, fun p hp h => (hg p hp h).2⟩⟩

private theorem odd_factor {m p : ℕ} (ho : Odd m) (hp : p.Prime)
    (hd : p ∣ m) (hlt : p < 7) : p = 3 ∨ p = 5 := by
  have hne : p ≠ 2 := by
    rintro rfl
    exact (Nat.prime_two.coprime_iff_not_dvd.mp ho.coprime_two_left) hd
  have h : ∀ i : Fin 7, i.val.Prime → i.val ≠ 2 → i.val = 3 ∨ i.val = 5 := by decide
  exact h ⟨p, hlt⟩ hp hne

private theorem small_obstruction (x : ZMod 3) (y : ZMod 5) :
    good x → good y → good (x + 3) → good (y + 3) →
    (good (x - 3) ∧ good (y - 3)) ∨ (good (x + 6) ∧ good (y + 6)) := by
  revert x y
  unfold good
  decide

private theorem small_no_pair (h15 : 15 ∣ M) (ho : Odd M)
    (hs : ∀ p : ℕ, p.Prime → p ∣ M → p < 7) (a : ZMod M) : ¬pair a := by
  have h3 : 3 ∣ M := dvd_trans (by decide : 3 ∣ 15) h15
  have h5 : 5 ∣ M := dvd_trans (by decide : 5 ∣ 15) h15
  have test (x : ZMod M) :
      ok x ↔ good (ZMod.castHom h3 (ZMod 3) x) ∧ good (ZMod.castHom h5 (ZMod 5) x) := by
    rw [local_ok]
    constructor
    · exact fun h => ⟨h 3 (by decide) h3, h 5 (by decide) h5⟩
    · intro hg p hp hd
      rcases odd_factor ho hp hd (hs p hp hd) with rfl | rfl
      · exact hg.1
      · exact hg.2
  simp only [pair, test, map_add, map_sub, map_ofNat]
  rintro ⟨⟨hx, hy⟩, ⟨hx', hy'⟩, hl, hr⟩
  exact (small_obstruction _ _ hx hy hx' hy').elim hl hr

private theorem cast_ne_zero_of_lt {q n : ℕ} (hn : 0 < n) (hlt : n < q) :
    (n : ZMod q) ≠ 0 :=
  fun h => (Nat.not_le_of_gt hlt) (Nat.le_of_dvd hn ((ZMod.natCast_eq_zero_iff n q).mp h))

private theorem large_good {q : ℕ} (hq : 7 ≤ q) :
    (good (-4 : ZMod q) ∧ good (-4 + 3 : ZMod q)) ∧
    (good (-6 : ZMod q) ∧ good (-6 + 3 : ZMod q)) := by
  have h1 : (1 : ZMod q) ≠ 0 := by
    simpa only [Nat.cast_one] using cast_ne_zero_of_lt (by decide : 0 < 1) (by omega : 1 < q)
  have h2 : (2 : ZMod q) ≠ 0 := cast_ne_zero_of_lt (by decide : 0 < 2) (by omega : 2 < q)
  have h3 : (3 : ZMod q) ≠ 0 := cast_ne_zero_of_lt (by decide : 0 < 3) (by omega : 3 < q)
  have h4 : (4 : ZMod q) ≠ 0 := cast_ne_zero_of_lt (by decide : 0 < 4) (by omega : 4 < q)
  have h6 : (6 : ZMod q) ≠ 0 := cast_ne_zero_of_lt (by decide : 0 < 6) (by omega : 6 < q)
  simp only [good, show (-4 + 2 : ZMod q) = -2 by ring,
    show (-4 + 3 : ZMod q) = -1 by ring, show (-1 + 2 : ZMod q) = 1 by ring,
    show (-6 + 2 : ZMod q) = -4 by ring, show (-6 + 3 : ZMod q) = -3 by ring,
    show (-3 + 2 : ZMod q) = -1 by ring, neg_ne_zero]
  exact ⟨⟨⟨h4, h2⟩, h1, h1⟩, ⟨h6, h4⟩, h3, h1⟩

-- Modulo p, -6 blocks the successor. Modulo 5, -4 blocks the predecessor.
private theorem prescribe_residues (p : ℕ) :
    ∃ a : ZMod M, ∀ q : ℕ, q.Prime → ∀ h : q ∣ M,
      ZMod.castHom h (ZMod q) a = if q = p then -6 else -4 := by
  let r (q : ℕ) : ZMod q := if q = p then -6 else -4
  obtain ⟨k, hk⟩ := Nat.chineseRemainderOfFinset (fun q => (r q).val) id M.primeFactors
    (fun _ h => (Nat.prime_of_mem_primeFactors h).ne_zero)
    (by
      intro i hi j hj hne
      exact (Nat.coprime_primes (Nat.prime_of_mem_primeFactors hi)
        (Nat.prime_of_mem_primeFactors hj)).mpr hne)
  refine ⟨(k : ZMod M), ?_⟩
  intro q hq h
  have : NeZero q := ⟨hq.ne_zero⟩
  rw [map_natCast]
  exact ((ZMod.natCast_eq_natCast_iff k (r q).val q).mpr
    (hk q (hq.mem_primeFactors' h))).trans (ZMod.natCast_zmod_val (r q))

private theorem make_pair (h15 : 15 ∣ M) (ho : Odd M)
    {p : ℕ} (hp : p.Prime) (hle : 7 ≤ p) (hd : p ∣ M) : ∃ a : ZMod M, pair a := by
  obtain ⟨a, ha⟩ := prescribe_residues (M := M) p
  have both (q : ℕ) (hq : q.Prime) (h : q ∣ M) :
      good (ZMod.castHom h (ZMod q) a) ∧ good (ZMod.castHom h (ZMod q) a + 3) := by
    rw [ha q hq h]
    by_cases he : q = p
    · rw [ite_eq_left he]
      exact (large_good (by omega : 7 ≤ q)).2
    rw [ite_eq_right he]
    by_cases hl : 7 ≤ q
    · exact (large_good hl).1
    rcases odd_factor ho hq h (Nat.lt_of_not_ge hl) with rfl | rfl <;> unfold good <;> decide
  refine ⟨a, (local_ok a).mpr (fun q hq h => (both q hq h).1), ?_, ?_, ?_⟩
  · apply (local_ok _).mpr
    intro q hq h
    rw [map_add, map_ofNat]
    exact (both q hq h).2
  · intro hl
    have h5 : 5 ∣ M := dvd_trans (by decide : 5 ∣ 15) h15
    have h := (local_ok _).mp hl 5 (by decide) h5
    rw [map_sub, map_ofNat, ha 5 (by decide) h5, ite_eq_right (by omega : 5 ≠ p)] at h
    exact (by unfold good; decide : ¬good (-4 - 3 : ZMod 5)) h
  · intro hr
    have h := ((local_ok _).mp hr p hp hd).1
    rw [map_add, map_ofNat, ha p hp hd, ite_eq_left rfl] at h
    exact h (neg_add_cancel _)

theorem pair_iff (h15 : 15 ∣ M) (ho : Odd M) :
    (∃ a : ZMod M, pair a) ↔ ∃ p : ℕ, p.Prime ∧ 7 ≤ p ∧ p ∣ M := by
  constructor
  · rintro ⟨a, ha⟩
    by_contra h
    exact small_no_pair h15 ho
      (fun p hp hd => Nat.lt_of_not_ge fun hl => h ⟨p, hp, hl, hd⟩) a ha
  · rintro ⟨p, hp, hl, hd⟩
    exact make_pair h15 ho hp hl hd

omit [NeZero M] in
private theorem eig_of_single {a : ZMod M} {x : ℝ} {v : ZMod M → ℝ}
    (hv : v a ≠ 0) (hl : v (a-3) = 0) (hr : v (a+3) = 0)
    (he : 2*v a - v (a-3) - v (a+3) = x * v a) : x = 2 := by
  apply mul_right_cancel₀ hv
  rw [hl, hr, sub_zero, sub_zero] at he
  exact he.symm

theorem eig_even_bound (hn : ∀ a : ZMod M, ok a → ¬ok (a+3))
    {x : ℝ} (he : eig M x) : x = 2 := by
  obtain ⟨v, ⟨a, hv⟩, hzero, hspec⟩ := he
  have ha : ok a := Classical.byContradiction fun h => hv (hzero a h)
  have hl : ¬ok (a-3) := by
    intro h
    exact hn (a-3) h (by simpa using ha)
  exact eig_of_single hv (hzero _ hl) (hzero _ (hn a ha)) (hspec a ha)

omit [NeZero M] in
private theorem eig_of_pair {a : ZMod M} {x : ℝ} {v : ZMod M → ℝ}
    (hzero : ∀ b, ¬ok b → v b = 0)
    (hspec : ∀ b, ok b → 2*v b - v (b-3) - v (b+3) = x * v b)
    (hp : pair a) (hv : v a ≠ 0 ∨ v (a+3) ≠ 0) :
    x = 1 ∨ x = 3 := by
  obtain ⟨ha, hb, hl, hr⟩ := hp
  have el := hspec a ha
  have er := hspec (a+3) hb
  rw [hzero _ hl] at el
  rw [add_sub_cancel_right, show a+3+3 = a+6 by ring, hzero _ hr] at er
  have el' : (2-x) * v a = v (a+3) := by linear_combination el
  have ha' : v a ≠ 0 := by
    intro h
    rcases hv with h' | h'
    · exact h' h
    · rw [h, mul_zero] at el'
      exact h' el'.symm
  have eq : (2-x)^2 = 1 := by
    apply mul_right_cancel₀ ha'
    calc
      (2-x)^2 * v a = (2-x) * ((2-x) * v a) := by ring
      _ = (2-x) * v (a+3) := by rw [el']
      _ = 1 * v a := by linear_combination er
  have hz : (x-1) * (x-3) = 0 := by linear_combination eq
  exact (mul_eq_zero.mp hz).imp sub_eq_zero.mp sub_eq_zero.mp

omit [NeZero M] in
private theorem eig_of_three
    (hcap : ∀ a : ZMod M, ¬(ok a ∧ ok (a+3) ∧ ok (a+6) ∧ ok (a+9)))
    {a : ZMod M} {x : ℝ} {v : ZMod M → ℝ}
    (hzero : ∀ b, ¬ok b → v b = 0)
    (hspec : ∀ b, ok b → 2*v b - v (b-3) - v (b+3) = x * v b)
    (hl : ok (a-3)) (ha : ok a) (hr : ok (a+3))
    (hv : v (a-3) ≠ 0 ∨ v a ≠ 0 ∨ v (a+3) ≠ 0) :
    x = 2 ∨ x = 2 - Real.sqrt 2 ∨ x = 2 + Real.sqrt 2 := by
  have hll : ¬ok (a-3-3) := by
    intro h
    apply hcap (a-3-3)
    rw [sub_add_cancel, show a-3-3+6 = a by ring, show a-3-3+9 = a+3 by ring]
    exact ⟨h, hl, ha, hr⟩
  have hrr : ¬ok (a+3+3) := by
    intro h
    apply hcap (a-3)
    rw [sub_add_cancel, show a-3+6 = a+3 by ring, show a-3+9 = a+3+3 by ring]
    exact ⟨hl, ha, hr, h⟩
  have el := hspec (a-3) hl
  have er := hspec (a+3) hr
  rw [sub_add_cancel, hzero _ hll] at el
  rw [add_sub_cancel_right, hzero _ hrr] at er
  have el' : (2-x) * v (a-3) = v a := by linear_combination el
  have er' : (2-x) * v (a+3) = v a := by linear_combination er
  have ec : (2-x) * v a = v (a-3) + v (a+3) := by linear_combination hspec a ha
  by_cases hx : x = 2
  · exact Or.inl hx
  right
  have hne : 2-x ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
  have ha' : v a ≠ 0 := by
    intro h
    rcases hv with h' | h' | h'
    · exact h' ((mul_eq_zero.mp (el'.trans h)).resolve_left hne)
    · exact h' h
    · exact h' ((mul_eq_zero.mp (er'.trans h)).resolve_left hne)
  have eq : (2-x)^2 = 2 := by
    apply mul_right_cancel₀ ha'
    calc
      (2-x)^2 * v a = (2-x) * ((2-x) * v a) := by ring
      _ = 2 * v a := by rw [ec, mul_add, el', er', two_mul]
  have hz : (x-(2 - Real.sqrt 2)) * (x-(2 + Real.sqrt 2)) = 0 := by
    have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    linear_combination eq - hs
  exact (mul_eq_zero.mp hz).imp sub_eq_zero.mp sub_eq_zero.mp

theorem eig_bound (hcap : ∀ a : ZMod M, ¬(ok a ∧ ok (a+3) ∧ ok (a+6) ∧ ok (a+9)))
    {x : ℝ} (he : eig M x) :
    x = 2 ∨ (x = 2 - Real.sqrt 2 ∨ x = 2 + Real.sqrt 2) ∨
      ((x = 1 ∨ x = 3) ∧ ∃ a : ZMod M, pair a) := by
  obtain ⟨v, ⟨a, hv⟩, hzero, hspec⟩ := he
  have ha : ok a := Classical.byContradiction fun h => hv (hzero a h)
  have three (b : ZMod M) (hl : ok (b-3)) (hb : ok b) (hr : ok (b+3))
      (h : v (b-3) ≠ 0 ∨ v b ≠ 0 ∨ v (b+3) ≠ 0) :=
    eig_of_three hcap hzero hspec hl hb hr h
  by_cases hl : ok (a-3)
  · by_cases hr : ok (a+3)
    · exact (three a hl ha hr (.inr (.inl hv))).imp_right Or.inl
    · by_cases hll : ok (a-3-3)
      · have h := three (a-3) hll hl (by simpa using ha) (.inr (.inr (by simpa using hv)))
        exact h.imp_right Or.inl
      · have hp : pair (a-3) := by
          unfold pair
          rw [sub_add_cancel, show a-3+6 = a+3 by ring]
          exact ⟨hl, ha, hll, hr⟩
        have h := eig_of_pair hzero hspec hp (.inr (by simpa using hv))
        exact .inr (.inr ⟨h, _, hp⟩)
  · by_cases hr : ok (a+3)
    · by_cases hrr : ok (a+3+3)
      · have h := three (a+3) (by simpa using ha) hr hrr (.inl (by simpa using hv))
        exact h.imp_right Or.inl
      · have hp : pair a := ⟨ha, hr, hl, by rwa [show a+6 = a+3+3 by ring]⟩
        have h := eig_of_pair hzero hspec hp (.inl hv)
        exact .inr (.inr ⟨h, _, hp⟩)
    · exact .inl (eig_of_single hv (hzero _ hl) (hzero _ hr) (hspec a ha))

omit [NeZero M] in
private theorem shifts_ne (h15 : 15 ∣ M) (a : ZMod M) :
    a + 3 ≠ a ∧ a + 6 ≠ a ∧ a + 6 ≠ a + 3 := by
  have h3 : (3 : ZMod M) ≠ 0 := by
    intro h
    have hi := congrArg (ZMod.castHom h15 (ZMod 15)) h
    simp only [map_ofNat, map_zero] at hi
    exact (by decide : (3 : ZMod 15) ≠ 0) hi
  have h6 : (6 : ZMod M) ≠ 0 := by
    intro h
    have hi := congrArg (ZMod.castHom h15 (ZMod 15)) h
    simp only [map_ofNat, map_zero] at hi
    exact (by decide : (6 : ZMod 15) ≠ 0) hi
  exact ⟨fun h => h3 (by linear_combination h), fun h => h6 (by linear_combination h),
    fun h => h3 (by linear_combination h)⟩

omit [NeZero M] in
private theorem ne_of_ok {i j : ZMod M} (hi : ok i) (hj : ¬ok j) : i ≠ j := by
  rintro rfl
  exact hj hi

theorem single_eig (a : ZMod M) (ha : ok a ∧ ¬ok (a - 3) ∧ ¬ok (a + 3)) :
    eig M 2 := by
  obtain ⟨ha, hl, hr⟩ := ha
  let v : ZMod M → ℝ := fun i => if i = a then 1 else 0
  refine ⟨v, ⟨a, by simp [v]⟩, ?_, ?_⟩
  · intro i hi
    simp [v, (ne_of_ok ha hi).symm]
  · intro i hi
    simp [v, sub_eq_iff_eq_add, ← eq_sub_iff_add_eq, ne_of_ok hi hl, ne_of_ok hi hr]

private theorem pair_mode (h15 : 15 ∣ M) (a : ZMod M) (ha : pair a) (x b : ℝ)
    (h0 : 2 - b = x) (h1 : 2 * b - 1 = x * b) : eig M x := by
  obtain ⟨ha, hb, hl, hr⟩ := ha
  let v : ZMod M → ℝ := fun i => if i = a then 1 else if i = a + 3 then b else 0
  have va : v a = 1 := by simp [v]
  have vb : v (a + 3) = b := by simp [v, (shifts_ne h15 a).1]
  have vz (i : ZMod M) (hi : ¬ok i) : v i = 0 := by
    simp [v, (ne_of_ok ha hi).symm, (ne_of_ok hb hi).symm]
  have h6 : a + 3 + 3 = a + 6 := by ring
  refine ⟨v, ⟨a, by simp [va]⟩, vz, ?_⟩
  intro i hi
  by_cases hia : i = a
  · rw [hia, va, vb, vz _ hl]
    simpa using h0
  by_cases hib : i = a + 3
  · rw [hib, vb, add_sub_cancel_right, va, h6, vz _ hr]
    simpa using h1
  simp [v, sub_eq_iff_eq_add, ← eq_sub_iff_add_eq, h6,
    hia, hib, ne_of_ok hi hl, ne_of_ok hi hr]

theorem pair_eig (h15 : 15 ∣ M) (a : ZMod M) (ha : pair a) : eig M 1 ∧ eig M 3 := by
  exact ⟨pair_mode h15 a ha 1 1 (by norm_num) (by norm_num),
    pair_mode h15 a ha 3 (-1) (by norm_num) (by norm_num)⟩

private theorem triple_mode (h15 : 15 ∣ M) (a : ZMod M)
    (ha : ok a ∧ ok (a + 3) ∧ ok (a + 6) ∧ ¬ok (a - 3) ∧ ¬ok (a + 9))
    (x b c : ℝ) (h0 : 2 - b = x) (h1 : 2 * b - 1 - c = x * b)
    (h2 : 2 * c - b = x * c) : eig M x := by
  obtain ⟨ha, hb, hc, hl, hr⟩ := ha
  obtain ⟨hba, hca, hcb⟩ := shifts_ne h15 a
  let v : ZMod M → ℝ := fun i =>
    if i = a then 1 else if i = a + 3 then b else if i = a + 6 then c else 0
  have va : v a = 1 := by simp [v]
  have vb : v (a + 3) = b := by simp [v, hba]
  have vc : v (a + 6) = c := by simp [v, hca, hcb]
  have vz (i : ZMod M) (hi : ¬ok i) : v i = 0 := by
    simp [v, (ne_of_ok ha hi).symm, (ne_of_ok hb hi).symm, (ne_of_ok hc hi).symm]
  have h6 : a + 3 + 3 = a + 6 := by ring
  have h9 : a + 6 + 3 = a + 9 := by ring
  have h63 : a + 6 - 3 = a + 3 := by ring
  refine ⟨v, ⟨a, by simp [va]⟩, vz, ?_⟩
  intro i hi
  by_cases hia : i = a
  · rw [hia, va, vb, vz _ hl]
    simpa using h0
  by_cases hib : i = a + 3
  · rw [hib, vb, add_sub_cancel_right, va, h6, vc]
    exact h1
  by_cases hic : i = a + 6
  · rw [hic, vc, h63, vb, h9, vz _ hr]
    simpa using h2
  simp [v, sub_eq_iff_eq_add, ← eq_sub_iff_add_eq, h6, h9, h63,
    hia, hib, hic, ne_of_ok hi hl, ne_of_ok hi hr]

theorem triple_eig (h15 : 15 ∣ M) (a : ZMod M)
    (ha : ok a ∧ ok (a + 3) ∧ ok (a + 6) ∧ ¬ok (a - 3) ∧ ¬ok (a + 9)) :
    eig M 2 ∧ eig M (2 - Real.sqrt 2) ∧ eig M (2 + Real.sqrt 2) := by
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  refine ⟨triple_mode h15 a ha 2 0 (-1) (by norm_num) (by norm_num) (by norm_num), ?_, ?_⟩
  · exact triple_mode h15 a ha (2 - Real.sqrt 2) (Real.sqrt 2) 1 rfl
      (by linear_combination hs) (by ring)
  · exact triple_mode h15 a ha (2 + Real.sqrt 2) (-Real.sqrt 2) 1 (by ring)
      (by linear_combination hs) (by ring)

open scoped Classical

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
private theorem distinct_steps (h15 : 15 ∣ M) (a : ZMod M) : a - 3 ≠ a + 3 := by
  intro he
  have h6 : (6 : ZMod M) = 0 := by
    have h : a + 6 = a + 0 := by
      calc
        a + 6 = (a + 3) + 3 := by ring
        _ = a + 0 := by rw [← he, sub_add_cancel, add_zero]
    exact add_left_cancel h
  have hNat : ((6 : ℕ) : ZMod M) = 0 := by simpa using h6
  have hd : 15 ∣ (6 : ℕ) := h15.trans ((ZMod.natCast_eq_zero_iff 6 M).mp hNat)
  exact (by decide : ¬ 15 ∣ (6 : ℕ)) hd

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
theorem H_apply (h15 : 15 ∣ M) (v : ZMod M → ℝ) (hv : ∀ a, ¬ok a → v a = 0)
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
    · simp [adj, hm, distinct_steps h15 i.val]
    · by_cases hp : j.val = i.val + 3
      · simp [adj, hp, (distinct_steps h15 i.val).symm]
      · simp [adj, hm, hp]
  rw [Matrix.toLin'_apply, H, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    Pi.sub_apply, he, Pi.smul_apply, smul_eq_mul]
  ring

/-- A real root of the restricted characteristic polynomial is equivalent to a
nonzero solution of the pointwise equations with zero boundary values. -/
theorem spec_iff (h15 : 15 ∣ M) (x : ℝ) : (H M).charpoly.eval x = 0 ↔ eig M x := by
  change (H M).charpoly.IsRoot x ↔ eig M x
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
    refine ⟨v, ⟨j.val, ?_⟩, hzero, ?_⟩
    · have hjw : v j.val = w j := congrFun hres j
      rw [hjw]
      exact hj
    · intro a ha
      let i : {a : ZMod M // ok a} := ⟨a, ha⟩
      have hiw : v a = w i := congrFun hres i
      have hr := H_apply h15 v hzero i
      rw [hres, hw.apply_eq_smul] at hr
      exact hr.symm.trans (congrArg (fun t : ℝ => x * t) hiw.symm)
  · rintro ⟨v, ⟨a, ha⟩, hzero, hv⟩
    let w : {a : ZMod M // ok a} → ℝ := fun j => v j.val
    refine Module.End.hasEigenvalue_of_hasEigenvector (x := w) ?_
    rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff]
    constructor
    · funext i
      exact (H_apply h15 v hzero i).trans (hv i.val i.property)
    · have hoka : ok a := by
        by_contra he
        exact ha (hzero a he)
      exact Function.ne_iff.mpr ⟨⟨a, hoka⟩, ha⟩

/-- For an even modulus the two neighbors of each surviving residue are excluded. -/
theorem even_spectrum (h15 : 15 ∣ M) (he : Even M) (x : ℝ) :
    (H M).charpoly.eval x = 0 ↔ x = 2 := by
  rw [spec_iff h15]
  constructor
  · exact eig_even_bound (no_edge he)
  · rintro rfl
    obtain ⟨a, ha⟩ := isolated he
    exact single_eig a ha

/-- For every odd multiple of 15, the three eigenvalues from a three-vertex path
occur. Exactly the other two values require a prime divisor of size at least 7. -/
theorem odd_spectrum (h15 : 15 ∣ M) (ho : Odd M) (x : ℝ) :
    (H M).charpoly.eval x = 0 ↔
      x = 2 ∨ (x = 2 - Real.sqrt 2 ∨ x = 2 + Real.sqrt 2) ∨
        ((x = 1 ∨ x = 3) ∧ ∃ p : ℕ, p.Prime ∧ 7 ≤ p ∧ p ∣ M) := by
  rw [spec_iff h15, ← pair_iff h15 ho]
  constructor
  · exact eig_bound (cap h15)
  · obtain ⟨a, ha⟩ := triple h15 ho
    obtain ⟨h2, hm, hp⟩ := triple_eig h15 a ha
    rintro (rfl | (rfl | rfl) | ⟨hx, b, hb⟩)
    · exact h2
    · exact hm
    · exact hp
    · rcases hx with rfl | rfl
      · exact (pair_eig h15 b hb).1
      · exact (pair_eig h15 b hb).2

/-- The three-value case. -/
theorem three_spectrum (h15 : 15 ∣ M) (ho : Odd M)
    (hs : ∀ p : ℕ, p.Prime → p ∣ M → p < 7) (x : ℝ) :
    (H M).charpoly.eval x = 0 ↔ x = 2 ∨ x = 2 - Real.sqrt 2 ∨ x = 2 + Real.sqrt 2 := by
  have hn : ¬ ∃ p : ℕ, p.Prime ∧ 7 ≤ p ∧ p ∣ M := by
    rintro ⟨p, hp, h, hd⟩
    exact (Nat.not_le_of_gt (hs p hp hd)) h
  simp only [odd_spectrum h15 ho, hn, and_false, or_false]

/-- The five-value case. -/
theorem five_spectrum (h15 : 15 ∣ M) (ho : Odd M)
    (hl : ∃ p : ℕ, p.Prime ∧ 7 ≤ p ∧ p ∣ M) (x : ℝ) :
    (H M).charpoly.eval x = 0 ↔
      x ∈ ({2 - Real.sqrt 2, 1, 2, 3, 2 + Real.sqrt 2} : Set ℝ) := by
  simp only [odd_spectrum h15 ho, hl, and_true, Set.mem_insert_iff, Set.mem_singleton_iff]
  tauto

/-- Count distinct real roots. Repeated eigenvalues are counted only once. -/
theorem spectrum_size (h15 : 15 ∣ M) :
    {x : ℝ | (H M).charpoly.eval x = 0}.ncard =
      if Even M then 1 else if ∃ p : ℕ, p.Prime ∧ 7 ≤ p ∧ p ∣ M then 5 else 3 := by
  have hlt : (1 : ℝ) < Real.sqrt 2 := by
    have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    have hn := Real.sqrt_nonneg (2 : ℝ)
    nlinarith
  by_cases he : Even M
  · rw [ite_eq_left he]
    simp only [even_spectrum h15 he, Set.ofPred_eq_eq_singleton, Set.ncard_singleton]
  rw [ite_eq_right he]
  have ho := Nat.not_even_iff_odd.mp he
  by_cases hl : ∃ p : ℕ, p.Prime ∧ 7 ≤ p ∧ p ∣ M
  · rw [ite_eq_left hl]
    have eq : {x : ℝ | (H M).charpoly.eval x = 0} =
        ({2 - Real.sqrt 2, 1, 2, 3, 2 + Real.sqrt 2} : Set ℝ) := by
      ext x
      exact five_spectrum h15 ho hl x
    rw [eq]
    rw [Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem, Set.ncard_singleton]
    all_goals first | finiteness | (simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; push Not; repeat' first | apply And.intro | (intro heq; linarith))
  · rw [ite_eq_right hl]
    have hs (p : ℕ) (hp : p.Prime) (hd : p ∣ M) : p < 7 :=
      Nat.lt_of_not_ge fun h => hl ⟨p, hp, h, hd⟩
    have eq : {x : ℝ | (H M).charpoly.eval x = 0} =
        ({2, 2 - Real.sqrt 2, 2 + Real.sqrt 2} : Set ℝ) := by
      ext x
      simpa only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff] using
        three_spectrum h15 ho hs x
    rw [eq]
    rw [Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem, Set.ncard_singleton]
    all_goals first | finiteness | (simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; push Not; repeat' first | apply And.intro | (intro heq; linarith))

end Wheel

#print axioms Wheel.cap
#print axioms Wheel.no_edge
#print axioms Wheel.isolated
#print axioms Wheel.triple
#print axioms Wheel.pair_iff
#print axioms Wheel.eig_even_bound
#print axioms Wheel.eig_bound
#print axioms Wheel.single_eig
#print axioms Wheel.pair_eig
#print axioms Wheel.triple_eig
#print axioms Wheel.adj_symm
#print axioms Wheel.H_symm
#print axioms Wheel.H_apply
#print axioms Wheel.spec_iff
#print axioms Wheel.even_spectrum
#print axioms Wheel.odd_spectrum
#print axioms Wheel.three_spectrum
#print axioms Wheel.five_spectrum
#print axioms Wheel.spectrum_size
