module
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.GroupTheory.Index
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Data.ZMod.QuotientRing
public import Mathlib.Algebra.Group.Pi.Units
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Order
public import Mathlib.Algebra.Polynomial.RingDivision
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Data.Nat.Squarefree

@[expose] public section

/-!
# Exact eigenvalue multiplicities for twin-residue graphs

The operator is twice the identity minus adjacency on residues a for which
a and a + 2 are units, with edges at steps of three in either direction.
For positive multiples of 15, three explicit prime products give the
characteristic polynomial and every real algebraic multiplicity. Reducing
to the product of distinct prime factors explains the common scale factor.
-/

namespace Wheel
open scoped Classical

/-- A translate avoids every forbidden nonunit at the offsets in S. -/
def allowed (S : Finset ℕ) {n : ℕ} (a : ZMod n) : Prop :=
  ∀ s ∈ S, IsUnit (a + (s : ZMod n))

/-- Number of translates surviving the entire offset test. -/
noncomputable def survivors (n : ℕ) (S : Finset ℕ) : ℕ :=
  Nat.card {a : ZMod n // allowed S a}

/-- Number of distinct forbidden classes at a prime p. Negation preserves cardinality. -/
noncomputable def localLoss (p : ℕ) (S : Finset ℕ) : ℕ :=
  (S.image (fun (a : ℕ) => (a : ZMod p))).card

/-- Combine the prime counts with the number of lifts from the squarefree modulus. -/
noncomputable def formula (n : ℕ) (S : Finset ℕ) : ℕ :=
  (n / ∏ p ∈ n.primeFactors, p) * ∏ p ∈ n.primeFactors, (p - localLoss p S)

/-- Retain both entries of a difference-two pair as units. -/
def ok {M : ℕ} (a : ZMod M) : Prop := IsUnit a ∧ IsUnit (a+2)

/-- Surviving residues, with no quotient by path or translation. -/
abbrev Vertex (M : ℕ) := {a : ZMod M // ok a}

/-- A surviving residue whose predecessor at step three does not survive. -/
abbrev Start (M : ℕ) := {a : ZMod M // ok a ∧ ¬ok (a-3)}

/-- Size of the path at a start, using the four-vertex exclusion. -/
noncomputable def len {M : ℕ} (a : Start M) : ℕ :=
  if ok (a.val+3) then (if ok (a.val+6) then 3 else 2) else 1

/-- Number of starts with a given path size. -/
noncomputable def countLen (M k : ℕ) : ℕ :=
  Nat.card {a : Start M // len a = k}

/-- A path start together with a valid position in that path. -/
abbrev Site (M : ℕ) := Σ a : Start M, Fin (len a)

/-- The residue corresponding to a path position. -/
def pos {M : ℕ} (i : Site M) : ZMod M :=
  i.1.val + (i.2.val : ZMod M)*3
theorem cap {M : ℕ} (h15 : 15 ∣ M) (a : ZMod M) :
    ¬(ok a ∧ ok (a+3) ∧ ok (a+6) ∧ ok (a+9)) := by
  have h5 : 5 ∣ M := dvd_trans (by decide : 5 ∣ 15) h15
  have local_cap : ∀ b : ZMod 5, ¬(ok b ∧ ok (b+3) ∧ ok (b+6) ∧ ok (b+9)) := by
    unfold ok
    decide
  have red {b : ZMod M} (hb : ok b) : ok (ZMod.castHom h5 (ZMod 5) b) := by
    refine ⟨hb.1.map (ZMod.castHom h5 (ZMod 5)), ?_⟩
    simpa only [map_add, map_ofNat] using hb.2.map (ZMod.castHom h5 (ZMod 5))
  rintro ⟨ha, hb, hc, hd⟩
  apply local_cap (ZMod.castHom h5 (ZMod 5) a)
  refine ⟨red ha, ?_, ?_, ?_⟩
  · simpa only [map_add, map_ofNat] using red hb
  · simpa only [map_add, map_ofNat] using red hc
  · simpa only [map_add, map_ofNat] using red hd
end Wheel

namespace Wheel

/-- Negated reduction sends a surviving class to the complement of the
offset residues. Each fiber has the size of the additive kernel. -/
theorem prime_power_count (p e : ℕ) (hp : p.Prime) (he : 0 < e) (S : Finset ℕ) :
    survivors (p^e) S = p^(e-1) * (p - localLoss p S) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hdiv : p ∣ p ^ e := dvd_pow_self p he.ne'
  let r := ZMod.castHom hdiv (ZMod p)
  let f : ZMod (p ^ e) →+ ZMod p := -r.toAddMonoidHom
  have hf : Function.Surjective f := neg_surjective.comp (ZMod.castHom_surjective hdiv)
  have hu (x : ZMod (p ^ e)) : IsUnit x ↔ r x ≠ 0 := by
    obtain ⟨n, rfl⟩ := ZMod.natCast_zmod_surjective x
    rw [ZMod.isUnit_natCast_iff_not_dvd_pow hp he, map_natCast, Ne,
      CharP.cast_eq_zero_iff (ZMod p) p]
  let B := S.image (fun (s : ℕ) => (s : ZMod p))
  have hallowed (a : ZMod (p ^ e)) : allowed S a ↔ f a ∈ Bᶜ := by
    change allowed S a ↔ -r a ∈ (S.image (fun (s : ℕ) => (s : ZMod p)))ᶜ
    rw [Finset.mem_compl, Finset.mem_image]
    constructor
    · rintro ha ⟨s, hs, hsa⟩
      apply (hu _).mp (ha s hs)
      rw [map_add, map_natCast]
      exact neg_eq_iff_add_eq_zero.mp hsa.symm
    · intro ha s hs
      rw [hu, map_add, map_natCast]
      exact fun h => ha ⟨s, hs, (neg_eq_iff_add_eq_zero.mpr h).symm⟩
  have hker : Nat.card f.ker = p ^ (e - 1) := by
    apply Nat.mul_right_cancel hp.pos
    rw [pow_sub_one_mul he.ne']
    have h := AddSubgroup.card_ker_mul_card_of_surjective hf
    rwa [Nat.card_eq_fintype_card (α := ZMod p), ZMod.card,
      Nat.card_eq_fintype_card (α := ZMod (p ^ e)), ZMod.card] at h
  let E : {a : ZMod (p ^ e) // allowed S a} ≃ ↥(Bᶜ) × f.ker :=
    calc
      _ ≃ Σ y : ↥(Bᶜ), {x // f x = y.val} :=
        (Equiv.sigmaSubtypeFiberEquivSubtype f hallowed).symm
      _ ≃ Σ _ : ↥(Bᶜ), ↥f.ker :=
        Equiv.sigmaCongrRight fun y => AddMonoidHom.fiberEquivKerOfSurjective hf y.val
      _ ≃ _ := Equiv.sigmaEquivProd _ _
  unfold survivors
  rw [Nat.card_congr E, Nat.card_prod, hker, mul_comm, Nat.card_eq_fintype_card,
    Fintype.card_coe, Finset.card_compl, ZMod.card]
  rfl

end Wheel

namespace Wheel

/-- Under the CRT, every shift is a unit precisely when it is a unit in each
prime-power coordinate. This works also for the empty product at n = 1. -/
private theorem survivors_crt (n : ℕ) [NeZero n] (S : Finset ℕ) :
    survivors n S = ∏ p ∈ n.primeFactors, survivors (p ^ n.factorization p) S := by
  let e := ZMod.equivPi n (NeZero.ne n)
  let β (p : n.primeFactors) := ZMod ((p : ℕ) ^ n.factorization p)
  have ha (a : ZMod n) : allowed S a ↔ ∀ p : n.primeFactors, allowed S (e a p) := by
    have hs (s : ℕ) : IsUnit (a + (s : ZMod n)) ↔
        ∀ p : n.primeFactors, IsUnit (e a p + (s : β p)) := by
      rw [← isUnit_map_iff e, map_add, map_natCast, Pi.isUnit_iff]
      simp only [Pi.add_apply, Pi.natCast_apply]
    exact ⟨fun h p s hS => (hs s).mp (h s hS) p,
      fun h s hS => (hs s).mpr fun p => h p s hS⟩
  let E : {a : ZMod n // allowed S a} ≃ (∀ p : n.primeFactors, {b : β p // allowed S b}) :=
    (Equiv.subtypeEquiv e.toEquiv (q := fun b => ∀ p, allowed S (b p)) ha).trans
      (Equiv.subtypePiEquivPi (p := fun _ b => allowed S b))
  rw [survivors, Nat.card_congr E, Nat.card_pi]
  exact Finset.prod_coe_sort n.primeFactors (fun p => survivors (p ^ n.factorization p) S)

private theorem lift_product (n : ℕ) [NeZero n] :
    (∏ p ∈ n.primeFactors, p ^ (n.factorization p - 1)) = n / ∏ p ∈ n.primeFactors, p := by
  have hpos : 0 < ∏ p ∈ n.primeFactors, p :=
    Finset.prod_pos fun _ h => Nat.pos_of_mem_primeFactors h
  have hprod : (∏ p ∈ n.primeFactors, p ^ (n.factorization p - 1)) *
      (∏ p ∈ n.primeFactors, p) = n := by
    rw [← Finset.prod_mul_distrib]
    refine Eq.trans ?_ (Nat.prod_primeFactors_pow_factorization (NeZero.ne n)).symm
    refine Finset.prod_congr rfl ?_
    intro p hp
    have he := (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd (NeZero.ne n)
      (Nat.dvd_of_mem_primeFactors hp)
    rw [← pow_succ, Nat.sub_add_cancel he]
  exact (Nat.mul_div_left _ hpos).symm.trans (congrArg (· / ∏ p ∈ n.primeFactors, p) hprod)

/-- Chinese remainder product for every finite offset set and every positive modulus. -/
theorem survivors_formula (n : ℕ) [NeZero n] (S : Finset ℕ) :
    survivors n S = formula n S := by
  rw [survivors_crt, formula, ← lift_product, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl ?_
  intro p hp
  have hprime := Nat.prime_of_mem_primeFactors hp
  exact prime_power_count p _ hprime
    (hprime.factorization_pos_of_dvd (NeZero.ne n) (Nat.dvd_of_mem_primeFactors hp)) S

end Wheel

namespace Wheel
open scoped Classical

variable {M : ℕ}

private noncomputable def rankAt (a : ZMod M) : ℕ :=
  if ok (a-3) then (if ok (a-6) then 2 else 1) else 0

private theorem rank_next (h15 : 15 ∣ M) {a : ZMod M}
    (ha : ok a) (hb : ok (a+3)) : rankAt (a+3) = rankAt a + 1 := by
  unfold rankAt
  rw [add_sub_cancel_right, show a+3-6 = a-3 by ring, ite_eq_left ha]
  by_cases hp : ok (a-3)
  · have hpp : ¬ok (a-6) := by
      intro hpp
      apply cap h15 (a-6)
      rw [show a-6+3 = a-3 by ring, sub_add_cancel, show a-6+9 = a+3 by ring]
      exact ⟨hpp, hp, ha, hb⟩
    rw [ite_eq_left hp, ite_eq_left hp, ite_eq_right hpp]
  · rw [ite_eq_right hp, ite_eq_right hp]

private theorem site_facts (i : Site M) : ok (pos i) ∧ rankAt (pos i) = i.2.val := by
  obtain ⟨s, t⟩ := i
  have hbound : t.val ≤ 2 := by
    have ht := t.isLt
    unfold len at ht
    split at ht
    · split at ht <;> omega
    · omega
  change ok (s.val + (t.val : ZMod M)*3) ∧
    rankAt (s.val + (t.val : ZMod M)*3) = t.val
  have ht := t.isLt
  unfold len at ht
  rcases (show t.val = 0 ∨ t.val = 1 ∨ t.val = 2 by omega) with h | h | h
  · rw [h, Nat.cast_zero, zero_mul, add_zero]
    exact ⟨s.property.1, by rw [rankAt, ite_eq_right s.property.2]⟩
  · rw [h, Nat.cast_one, one_mul]
    have h3 : ok (s.val+3) := by
      by_contra hn
      rw [h, ite_eq_right hn] at ht
      omega
    refine ⟨h3, ?_⟩
    rw [rankAt, add_sub_cancel_right, show s.val+3-6 = s.val-3 by ring,
      ite_eq_left s.property.1, ite_eq_right s.property.2]
  · rw [h, Nat.cast_ofNat, show (2 : ZMod M)*3 = 6 by ring]
    have h3 : ok (s.val+3) := by
      by_contra hn
      rw [h, ite_eq_right hn] at ht
      omega
    have h6 : ok (s.val+6) := by
      by_contra hn
      rw [h, ite_eq_left h3, ite_eq_right hn] at ht
      omega
    refine ⟨h6, ?_⟩
    rw [rankAt, show s.val+6-3 = s.val+3 by ring, add_sub_cancel_right, ite_eq_left h3,
      ite_eq_left s.property.1]

private theorem pos_injective : Function.Injective (pos (M := M)) := by
  intro i j heq
  have hr : i.2.val = j.2.val := by
    rw [← (site_facts i).2, ← (site_facts j).2, heq]
  have hs : i.1 = j.1 := by
    apply Subtype.ext
    unfold pos at heq
    rw [hr] at heq
    exact add_right_cancel heq
  obtain ⟨s, t⟩ := i
  obtain ⟨u, w⟩ := j
  change s = u at hs
  subst u
  have hw : t = w := Fin.ext hr
  rw [hw]

private theorem pos_surjective (h15 : 15 ∣ M) (a : ZMod M) (ha : ok a) :
    ∃ i : Site M, pos i = a := by
  by_cases hp : ok (a-3)
  · by_cases hpp : ok (a-6)
    · have hm : ¬ok (a-6-3) := by
        intro hm
        apply cap h15 (a-6-3)
        rw [sub_add_cancel, show a-6-3+6 = a-3 by ring, show a-6-3+9 = a by ring]
        exact ⟨hm, hpp, hp, ha⟩
      let s : Start M := ⟨a-6, hpp, hm⟩
      have ht : 2 < len s := by
        have h3 : ok (s.val+3) := by
          change ok (a-6+3)
          rwa [show a-6+3 = a-3 by ring]
        have h6 : ok (s.val+6) := by
          change ok (a-6+6)
          rwa [sub_add_cancel]
        rw [len, ite_eq_left h3, ite_eq_left h6]
        decide
      refine ⟨⟨s, ⟨2, ht⟩⟩, ?_⟩
      change a-6 + (↑(2 : ℕ) : ZMod M)*3 = a
      push_cast
      ring
    · have hm : ¬ok (a-3-3) := by rwa [show a-3-3 = a-6 by ring]
      let s : Start M := ⟨a-3, hp, hm⟩
      have ht : 1 < len s := by
        have h3 : ok (s.val+3) := by
          change ok (a-3+3)
          rwa [sub_add_cancel]
        rw [len, ite_eq_left h3]
        split <;> decide
      refine ⟨⟨s, ⟨1, ht⟩⟩, ?_⟩
      change a-3 + (↑(1 : ℕ) : ZMod M)*3 = a
      rw [Nat.cast_one, one_mul, sub_add_cancel]
  · let s : Start M := ⟨a, ha, hp⟩
    have ht : 0 < len s := by
      unfold len
      split
      · split <;> decide
      · decide
    refine ⟨⟨s, ⟨0, ht⟩⟩, ?_⟩
    change a + (↑(0 : ℕ) : ZMod M)*3 = a
    rw [Nat.cast_zero, zero_mul, add_zero]

/-- The oriented step-three graph is a disjoint union of the indicated paths. -/
theorem index_paths {M : ℕ} [NeZero M] (h15 : 15 ∣ M) :
    ∃ e : Site M ≃ Vertex M, (∀ i, (e i).val = pos i) ∧
      (∀ i j : Site M, pos j = pos i + 3 ↔ i.1 = j.1 ∧ j.2.val = i.2.val + 1) := by
  let f : Site M → Vertex M := fun i => ⟨pos i, (site_facts i).1⟩
  have hf : Function.Bijective f := by
    refine ⟨fun i j h => pos_injective (congrArg Subtype.val h), ?_⟩
    intro a
    obtain ⟨i, hi⟩ := pos_surjective h15 a.val a.property
    exact ⟨i, Subtype.ext hi⟩
  refine ⟨Equiv.ofBijective f hf, fun i => rfl, ?_⟩
  intro i j
  constructor
  · intro heq
    have hr : j.2.val = i.2.val + 1 := by
      rw [← (site_facts j).2, ← (site_facts i).2, heq]
      exact rank_next h15 (site_facts i).1 (by rw [← heq]; exact (site_facts j).1)
    refine ⟨Subtype.ext ?_, hr⟩
    unfold pos at heq
    rw [hr, Nat.cast_add, Nat.cast_one, add_mul, one_mul, ← add_assoc] at heq
    exact (add_right_cancel (add_right_cancel heq)).symm
  · rintro ⟨hs, hr⟩
    unfold pos
    rw [hr, Nat.cast_add, Nat.cast_one, add_mul, one_mul, ← add_assoc, congrArg Subtype.val hs]

end Wheel

namespace Wheel
open scoped Classical

private noncomputable def tally {α : Type} (p : α → Prop) : ℕ := Nat.card (Subtype p)

private theorem tally_congr {α : Type} {p q : α → Prop} (h : ∀ a, p a ↔ q a) :
    tally p = tally q :=
  Nat.card_congr (Equiv.subtypeEquivRight h)

private theorem tally_split {α : Type} [Finite α] (p q : α → Prop) :
    tally p = tally (fun a => p a ∧ q a) + tally (fun a => p a ∧ ¬q a) := by
  unfold tally
  rw [← Nat.card_congr (Equiv.sumCompl (fun a : Subtype p => q a.val)), Nat.card_sum]
  exact congrArg₂ Nat.add (Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter p q))
    (Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter p (fun a => ¬q a)))

variable {M : ℕ} [NeZero M]

/-- A window either extends one step to the left or begins a component.
Translation by three counts extended windows from their leftmost vertex. -/
private theorem tally_windows (p : ZMod M → Prop) :
    tally p = tally (fun a => ok a ∧ p (a+3)) + tally (fun a => p a ∧ ¬ok (a-3)) := by
  rw [tally_split p (fun a => ok (a-3))]
  refine congrArg₂ Nat.add (Eq.symm ?_) rfl
  unfold tally
  refine Nat.card_congr (Equiv.subtypeEquiv (Equiv.addRight 3) ?_)
  intro a
  change ok a ∧ p (a+3) ↔ p (a+3) ∧ ok (a+3-3)
  rw [add_sub_cancel_right, and_comm]

omit [NeZero M] in
private theorem count_as (k : ℕ) :
    countLen M k = tally (fun a : ZMod M => (ok a ∧ ¬ok (a-3)) ∧
      (if ok (a+3) then (if ok (a+6) then (3 : ℕ) else 2) else 1) = k) := by
  exact Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter
    (fun a : ZMod M => ok a ∧ ¬ok (a-3))
    (fun a => (if ok (a+3) then (if ok (a+6) then (3 : ℕ) else 2) else 1) = k))

/-- The three sieve sizes count windows of one, two and three consecutive vertices. -/
theorem count_identities (h15 : 15 ∣ M) :
    survivors M {0,2} = countLen M 1 + 2*countLen M 2 + 3*countLen M 3 ∧
    survivors M {0,2,3,5} = countLen M 2 + 2*countLen M 3 ∧
    survivors M {0,2,3,5,6,8} = countLen M 3 := by
  let start := fun a : ZMod M => ok a ∧ ¬ok (a-3)
  let two := fun a : ZMod M => ok a ∧ ok (a+3)
  let three := fun a : ZMod M => ok a ∧ ok (a+3) ∧ ok (a+6)
  have s1 : survivors M {0,2} = tally (@ok M) := by
    apply tally_congr
    intro a
    simp [allowed, ok]
  have s2 : survivors M {0,2,3,5} = tally two := by
    apply tally_congr
    intro a
    simp [allowed, two, ok, and_assoc, show a+3+2 = a+5 by ring]
  have s3 : survivors M {0,2,3,5,6,8} = tally three := by
    apply tally_congr
    intro a
    simp [allowed, three, ok, and_assoc, show a+3+2 = a+5 by ring, show a+6+2 = a+8 by ring]
  have w1 : tally (@ok M) = tally two + tally start := tally_windows ok
  have w2 : tally two = tally three + tally (fun a => start a ∧ ok (a+3)) := by
    rw [tally_windows two]
    refine congrArg₂ Nat.add (tally_congr ?_) (tally_congr ?_)
    · intro a
      simp only [two, three, show a+3+3 = a+6 by ring]
    · intro a
      exact and_right_comm
  have w3 : tally three = countLen M 3 := by
    rw [count_as]
    apply tally_congr
    intro a
    have left : three a → ¬ok (a-3) := by
      intro h hl
      apply cap h15 (a-3)
      rw [sub_add_cancel, show a-3+6 = a+3 by ring, show a-3+9 = a+6 by ring]
      exact ⟨hl, h⟩
    constructor
    · intro h
      exact ⟨⟨h.1, left h⟩, by simp [h.2.1, h.2.2]⟩
    · rintro ⟨⟨h, _⟩, hk⟩
      by_cases h3 : ok (a+3)
      · by_cases h6 : ok (a+6)
        · exact ⟨h, h3, h6⟩
        · simp [h3, h6] at hk
      · simp [h3] at hk
  have b1 : tally start = tally (fun a => start a ∧ ok (a+3)) + countLen M 1 := by
    rw [tally_split start (fun a => ok (a+3)), count_as]
    refine congrArg₂ Nat.add rfl (tally_congr ?_)
    intro a
    by_cases h3 : ok (a+3) <;> by_cases h6 : ok (a+6) <;> simp [start, h3, h6]
  have b2 : tally (fun a => start a ∧ ok (a+3)) = countLen M 3 + countLen M 2 := by
    rw [tally_split (fun a => start a ∧ ok (a+3)) (fun a => ok (a+6)),
      count_as, count_as]
    refine congrArg₂ Nat.add (tally_congr ?_) (tally_congr ?_)
    all_goals
      intro a
      by_cases h3 : ok (a+3) <;> by_cases h6 : ok (a+6) <;> simp [start, h3, h6]
  rw [s1, s2, s3, w1, w2, w3, b1, b2]
  exact ⟨by ring, by ring, rfl⟩

end Wheel

namespace Wheel
open scoped Classical
open Polynomial

/-- Adjacency on the retained residues. -/
noncomputable def adj (M : ℕ) [NeZero M] : Matrix (Vertex M) (Vertex M) ℝ :=
  Matrix.of fun i j => if j.val = i.val - 3 ∨ j.val = i.val + 3 then 1 else 0

/-- Keep the diagonal two, also at endpoints and isolated vertices. -/
noncomputable def H (M : ℕ) [NeZero M] : Matrix (Vertex M) (Vertex M) ℝ :=
  (2 : ℝ) • (1 : Matrix _ _ ℝ) - adj M

/-- The operator on a path with k vertices and constant diagonal two. -/
noncomputable def path (k : ℕ) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun i j => (if i = j then 2 else 0) -
    if i.val = j.val + 1 ∨ j.val = i.val + 1 then 1 else 0

theorem one_poly : (path 1).charpoly = X - C 2 := by
  rw [Matrix.charpoly, Matrix.det_fin_one]
  simp [path]

theorem two_poly : (path 2).charpoly = (X - C 1) * (X - C 3) := by
  rw [Matrix.charpoly, Matrix.det_fin_two]
  simp [path, map_ofNat]
  ring

theorem three_poly : (path 3).charpoly = (X - C 2) * (X^2 - C 4 * X + C 2) := by
  rw [Matrix.charpoly, Matrix.det_fin_three]
  simp [path, map_ofNat]
  ring

theorem len_cases {M : ℕ} (a : Start M) : len a = 1 ∨ len a = 2 ∨ len a = 3 := by
  unfold len
  split_ifs <;> simp

private def fiberEquiv {M : ℕ} (a : Start M) :
    Fin (len a) ≃ {i : Site M // i.1 = a} where
  toFun i := ⟨⟨a,i⟩,rfl⟩
  invFun x := x.property ▸ x.val.2
  left_inv _ := rfl
  right_inv := by rintro ⟨⟨b,i⟩,h⟩; change b = a at h; subst b; rfl

private theorem prod_len {M : ℕ} [NeZero M] (k : ℕ) (q : Polynomial ℝ) :
    (∏ a : Start M, if len a = k then q else 1) = q ^ countLen M k := by
  rw [← Finset.prod_filter, Finset.prod_const, countLen, Nat.card_eq_fintype_card,
    Fintype.card_subtype]

theorem group_paths (M : ℕ) [NeZero M] :
    (∏ a : Start M, (path (len a)).charpoly) =
      (X - C 2)^(countLen M 1 + countLen M 3) *
      ((X - C 1)*(X - C 3))^(countLen M 2) *
      (X^2 - C 4 * X + C 2)^(countLen M 3) := by
  have h (a : Start M) : (path (len a)).charpoly =
      (if len a = 1 then X - C 2 else 1) *
      (if len a = 2 then (X - C 1)*(X - C 3) else 1) *
      (if len a = 3 then (X - C 2)*(X^2 - C 4 * X + C 2) else 1) := by
    rcases len_cases a with h|h|h <;> rw [h] <;> simp [one_poly, two_poly, three_poly]
  simp only [h, Finset.prod_mul_distrib, prod_len, mul_pow, pow_add]
  ring

/-- Reindex the *actual* restricted matrix by the start of its component
and its offset in that path. No edge connects distinct starts. -/
theorem charpoly_paths {M : ℕ} [NeZero M] (h15 : 15 ∣ M) :
    (H M).charpoly = ∏ a : Start M, (path (len a)).charpoly := by
  obtain ⟨e, hpos, hstep⟩ := index_paths h15
  let K := Matrix.reindex e.symm e.symm (H M)
  let b : Site M → Start M := fun x => x.1
  have entry (i j : Site M) : K i j = (if i = j then 2 else 0) -
      (if (j.1 = i.1 ∧ i.2.val = j.2.val + 1) ∨ (i.1 = j.1 ∧ j.2.val = i.2.val + 1)
       then 1 else 0) := by
    change H M (e i) (e j) = _
    have back : (e j).val = (e i).val - 3 ↔ j.1 = i.1 ∧ i.2.val = j.2.val + 1 := by
      rw [hpos, hpos, eq_sub_iff_add_eq, eq_comm, hstep]
    have fwd : (e j).val = (e i).val + 3 ↔ i.1 = j.1 ∧ j.2.val = i.2.val + 1 := by
      rw [hpos, hpos, hstep]
    simp [H, adj, Matrix.one_apply, back, fwd]
  let : LinearOrder (Start M) := (Fintype.equivFin (Start M)).linearOrder
  have htri : K.BlockTriangular b := by
    intro i j hlt
    have hn : i.1 ≠ j.1 := ne_of_gt hlt
    have hne : i ≠ j := fun h => hn (congrArg b h)
    simp [entry, hne, hn, Ne.symm hn]
  have hi : Finset.image b Finset.univ = Finset.univ := by
    refine Finset.eq_univ_of_forall fun a => ?_
    have hp : 0 < len a := by rcases len_cases a with h|h|h <;> omega
    exact Finset.mem_image.mpr ⟨⟨a, ⟨0,hp⟩⟩, Finset.mem_univ _, rfl⟩
  have hK : K.charpoly = (H M).charpoly := Matrix.charpoly_reindex e.symm (H M)
  rw [← hK, htri.charpoly, hi]
  apply Finset.prod_congr rfl
  intro a _
  let f : Fin (len a) ≃ {i // b i = a} := fiberEquiv a
  have eq : Matrix.reindex f.symm f.symm (K.toSquareBlock b a) = path (len a) := by
    ext i j
    change K ⟨a,i⟩ ⟨a,j⟩ = _
    rw [entry]
    simp [path]
  rw [← eq, Matrix.charpoly_reindex]

end Wheel

namespace Wheel
open Polynomial

private theorem linearPowerMultiplicity (x y : ℝ) (n : ℕ) :
    ((X - C y)^n).rootMultiplicity x = if x = y then n else 0 := by
  by_cases h : x = y
  · rw [ite_eq_left h, h, rootMultiplicity_X_sub_C_pow]
  · rw [ite_eq_right h]
    apply rootMultiplicity_eq_zero
    rw [IsRoot, eval_pow, eval_sub, eval_X, eval_C]
    exact pow_ne_zero n (sub_ne_zero.mpr h)

private theorem quadratic_factor :
    (X^2 - C 4 * X + C 2 : Polynomial ℝ) =
      (X - C (2 - Real.sqrt 2)) * (X - C (2 + Real.sqrt 2)) := by
  have hs : C (Real.sqrt 2)^2 = (2 : Polynomial ℝ) := by
    rw [← map_pow, Real.sq_sqrt (by norm_num), map_ofNat]
  simp only [map_sub, map_add, map_ofNat]
  linear_combination hs

theorem multiplicity_poly (a b c : ℕ) (x : ℝ) :
    ((X - C 2)^a * ((X - C 1)*(X - C 3))^b *
      (X^2 - C 4 * X + C 2)^c : Polynomial ℝ).rootMultiplicity x =
      if x = 2 then a else if x = 1 ∨ x = 3 then b
        else if x = 2 - Real.sqrt 2 ∨ x = 2 + Real.sqrt 2 then c else 0 := by
  have hn (y : ℝ) (n : ℕ) : (X - C y)^n ≠ 0 := ((monic_X_sub_C y).pow n).ne_zero
  have hb := mul_ne_zero (hn 1 b) (hn 3 b)
  have hc := mul_ne_zero (hn (2 - Real.sqrt 2) c) (hn (2 + Real.sqrt 2) c)
  have hab := mul_ne_zero (hn 2 a) hb
  rw [quadratic_factor, mul_pow, mul_pow, rootMultiplicity_mul (mul_ne_zero hab hc),
      rootMultiplicity_mul hab, rootMultiplicity_mul hb, rootMultiplicity_mul hc]
  simp only [linearPowerMultiplicity, ite_or]
  have hs : 1 < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  split_ifs <;> (try simp only [zero_add, add_zero]) <;> linarith

end Wheel

namespace Wheel

/-- The product of distinct prime divisors is positive, even for the empty product. -/
theorem rad_nezero (M : ℕ) : (∏ p ∈ M.primeFactors, p) ≠ 0 :=
  (Nat.squarefree_prod_primeFactors M).ne_zero

/-- Passing to the radical preserves the divisibility needed for the path length bound. -/
theorem rad_mult15 {M : ℕ} [NeZero M] (h : 15 ∣ M) : 15 ∣ ∏ p ∈ M.primeFactors, p := by
  have h15 : Squarefree (15 : ℕ) := by
    exact (Nat.squarefree_mul (by decide : Nat.Coprime 3 5)).mpr
      ⟨Nat.prime_three.squarefree, (by decide : Nat.Prime 5).squarefree⟩
  rw [← Nat.prod_primeFactors_of_squarefree h15]
  exact Finset.prod_dvd_prod_of_subset _ _ _ (Nat.primeFactors_mono h (NeZero.ne M))

/-- Each admissible residue modulo the radical contributes the same number of lifts. -/
theorem formula_lift (M : ℕ) [NeZero M] (S : Finset ℕ) :
    formula M S = (M / ∏ p ∈ M.primeFactors, p) * formula (∏ p ∈ M.primeFactors, p) S := by
  unfold formula
  rw [Nat.primeFactors_prod_primeFactors, Nat.div_self (Nat.pos_of_ne_zero (rad_nezero M)), one_mul]

end Wheel

namespace Wheel
open Polynomial
open scoped Classical

/-- Consecutive surviving windows of lengths one, two and three, as prime products. -/
noncomputable def V (M : ℕ) : ℕ := formula M {0,2}
noncomputable def E (M : ℕ) : ℕ := formula M {0,2,3,5}
noncomputable def T (M : ℕ) : ℕ := formula M {0,2,3,5,6,8}

/-- Number of copies of the central eigenvalue, including one per triple. -/
noncomputable def center (M : ℕ) : ℕ := V M + 2*T M - 2*E M
/-- Number of copies of each of 1 and 3. -/
noncomputable def paired (M : ℕ) : ℕ := E M - 2*T M

variable {M : ℕ} [NeZero M]

/-- Count the maximal paths directly from the prime divisors and their lifts. -/
theorem component_counts (h15 : 15 ∣ M) :
    countLen M 1 = V M + T M - 2*E M ∧
    countLen M 2 = paired M ∧ countLen M 3 = T M ∧
    countLen M 1 + countLen M 3 = center M := by
  have h := count_identities h15
  simp only [survivors_formula] at h
  unfold center paired V E T
  omega

/-- The characteristic polynomial of the restricted operator on the actual residues. -/
theorem characteristic (h15 : 15 ∣ M) :
    (H M).charpoly = (X - C 2)^(center M) * ((X - C 1)*(X - C 3))^(paired M) *
      (X^2 - C 4 * X + C 2)^(T M) := by
  obtain ⟨_, h2, h3, h13⟩ := component_counts h15
  rw [charpoly_paths h15, group_paths, h13, h2, h3]

/-- Algebraic multiplicity at any real point, including all absent values. -/
theorem multiplicity (h15 : 15 ∣ M) (x : ℝ) :
    (H M).charpoly.rootMultiplicity x =
      if x = 2 then center M else if x = 1 ∨ x = 3 then paired M
        else if x = 2 - Real.sqrt 2 ∨ x = 2 + Real.sqrt 2 then T M else 0 := by
  rw [characteristic h15, multiplicity_poly]

/-- The five multiplicities sum to the size of the actual vertex set. -/
theorem accounts_for_all (h15 : 15 ∣ M) :
    center M + 2 * paired M + 2 * T M = Nat.card (Vertex M) := by
  have h := count_identities h15
  have hv : survivors M {0,2} = Nat.card (Vertex M) := by
    refine Nat.card_congr (Equiv.subtypeEquivRight fun a => ?_)
    simp [allowed, ok]
  rw [← hv]
  simp only [survivors_formula] at h ⊢
  unfold center paired V E T
  omega

private theorem scale_counts {r : ℕ} (hr : r = ∏ p ∈ M.primeFactors, p) :
    center M = (M/r) * center r ∧ paired M = (M/r) * paired r ∧ T M = (M/r) * T r := by
  have f (S : Finset ℕ) : formula M S = (M/r) * formula r S := by
    rw [hr, formula_lift M]
  have v : V M = (M/r) * V r := f _
  have e : E M = (M/r) * E r := f _
  have t : T M = (M/r) * T r := f _
  unfold center paired
  rw [v, e, t, Nat.mul_sub, Nat.mul_add, Nat.mul_sub, mul_left_comm 2 (M/r),
    mul_left_comm 2 (M/r)]
  exact ⟨rfl, rfl, rfl⟩

/-- Removing repeated prime factors gives the base characteristic polynomial. -/
theorem characteristic_lift (h15 : 15 ∣ M) (r : ℕ) [NeZero r]
    (hr : r = ∏ p ∈ M.primeFactors, p) :
    (H M).charpoly = (H r).charpoly ^ (M/r) := by
  have h15r : 15 ∣ r := hr.symm ▸ rad_mult15 h15
  obtain ⟨ha,hb,hc⟩ := scale_counts hr
  rw [characteristic h15, characteristic h15r, ha, hb, hc]
  simp only [mul_pow, mul_comm (M/r), pow_mul]

/-- Every real root multiplicity scales by the same integer. -/
theorem multiplicity_lift (h15 : 15 ∣ M) (r : ℕ) [NeZero r]
    (hr : r = ∏ p ∈ M.primeFactors, p) (x : ℝ) :
    (H M).charpoly.rootMultiplicity x = (M/r) * (H r).charpoly.rootMultiplicity x := by
  have h15r : 15 ∣ r := hr.symm ▸ rad_mult15 h15
  obtain ⟨ha,hb,hc⟩ := scale_counts hr
  rw [multiplicity h15, multiplicity h15r, ha, hb, hc]
  split_ifs <;> simp

end Wheel

namespace Wheel

/-- Reduction to the radical preserves starts and their lengths. Each start
downstairs has one lift for each element of the additive kernel. -/
theorem start_lift {M r : ℕ} [NeZero M] [NeZero r]
    (hr : r = ∏ p ∈ M.primeFactors, p) (hd : r ∣ M) :
    ∃ f : Start M ≃ Fin (M/r) × Start r,
      (∀ a, (f a).2.val = ZMod.castHom hd (ZMod r) a.val) ∧
      ∀ a, len (f a).2 = len a := by
  let π := ZMod.castHom hd (ZMod r)
  let g := π.toAddMonoidHom
  have hg : Function.Surjective g := ZMod.castHom_surjective hd
  have hu (x : ZMod M) : IsUnit x ↔ IsUnit (π x) := by
    obtain ⟨n, rfl⟩ := ZMod.natCast_zmod_surjective x
    rw [map_natCast, ZMod.isUnit_iff_coprime, ZMod.isUnit_iff_coprime]
    refine ⟨fun h => h.of_dvd_right hd, fun h => Nat.coprime_of_dvd ?_⟩
    intro p hp hpn hpm
    have hpr : p ∣ r := by
      rw [hr]
      exact Finset.dvd_prod_of_mem _ (hp.mem_primeFactors' hpm)
    exact Nat.not_coprime_of_dvd_of_dvd hp.one_lt hpn hpr h
  have hok (x : ZMod M) : ok x ↔ ok (π x) := by
    unfold ok
    rw [hu x, hu (x + 2), map_add, map_ofNat]
  have hs (x : ZMod M) : (ok x ∧ ¬ok (x - 3)) ↔ (ok (g x) ∧ ¬ok (g x - 3)) := by
    change (ok x ∧ ¬ok (x - 3)) ↔ (ok (π x) ∧ ¬ok (π x - 3))
    rw [hok x, hok (x - 3), map_sub, map_ofNat]
  have hk : Nat.card g.ker = M / r := by
    apply Nat.mul_right_cancel (Nat.pos_of_ne_zero (NeZero.ne r))
    rw [Nat.div_mul_cancel hd]
    have h := AddSubgroup.card_ker_mul_card_of_surjective hg
    rwa [Nat.card_eq_fintype_card (α := ZMod r), ZMod.card,
      Nat.card_eq_fintype_card (α := ZMod M), ZMod.card] at h
  let f : Start M ≃ Fin (M/r) × Start r :=
    calc
      _ ≃ Σ y : Start r, {x // g x = y.val} :=
        (Equiv.sigmaSubtypeFiberEquivSubtype g hs).symm
      _ ≃ Σ _ : Start r, ↥g.ker :=
        Equiv.sigmaCongrRight fun y => AddMonoidHom.fiberEquivKerOfSurjective hg y.val
      _ ≃ Start r × ↥g.ker := Equiv.sigmaEquivProd _ _
      _ ≃ ↥g.ker × Start r := Equiv.prodComm _ _
      _ ≃ _ := Equiv.prodCongr (Finite.equivFinOfCardEq hk) (Equiv.refl _)
  have hproj (a : Start M) : (f a).2.val = π a.val := rfl
  refine ⟨f, hproj, fun a => ?_⟩
  have h3 := hok (a.val + 3)
  have h6 := hok (a.val + 6)
  rw [map_add, map_ofNat] at h3 h6
  unfold len
  rw [hproj a, ← h3, ← h6]

end Wheel

namespace Wheel

/-- The path copy is determined by its start. Its coordinate is unchanged by reduction. -/
private theorem graph_of_starts {M r : ℕ} [NeZero M] [NeZero r]
    (h15 : 15 ∣ M) (hr15 : 15 ∣ r) (hd : r ∣ M)
    (f : Start M ≃ Fin (M/r) × Start r)
    (hf : ∀ a, (f a).2.val = ZMod.castHom hd (ZMod r) a.val)
    (hlen : ∀ a, len (f a).2 = len a) :
    ∃ e : Vertex M ≃ Fin (M/r) × Vertex r,
      (∀ u, (e u).2.val = ZMod.castHom hd (ZMod r) u.val) ∧
      ∀ u v, v.val = u.val + 3 ↔
        (e u).1 = (e v).1 ∧ (e v).2.val = (e u).2.val + 3 := by
  obtain ⟨large, hlarge, edgeL⟩ := index_paths h15
  obtain ⟨small, hsmall, edgeS⟩ := index_paths hr15
  let regroup : (Σ a : Fin (M/r) × Start r, Fin (len a.2)) ≃ Fin (M/r) × Site r :=
    { toFun := fun i => (i.1.1, ⟨i.1.2, i.2⟩)
      invFun := fun i => ⟨(i.1, i.2.1), i.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let sites : Site M ≃ Fin (M/r) × Site r :=
    (Equiv.sigmaCongr (β₁ := fun a => Fin (len a)) (β₂ := fun a => Fin (len a.2))
      f (fun a => finCongr (hlen a).symm)).trans regroup
  let e := large.symm.trans (sites.trans (Equiv.prodCongr (Equiv.refl _) small))
  have hpos (u : Vertex M) : u.val = pos (large.symm u) := by
    rw [← hlarge, large.apply_symm_apply]
  refine ⟨e, ?_, ?_⟩
  · intro u
    change (small (sites (large.symm u)).2).val = _
    rw [hsmall, hpos u]
    let i := large.symm u
    change (f i.1).2.val + (i.2.val : ZMod r)*3 =
      ZMod.castHom hd (ZMod r) (i.1.val + (i.2.val : ZMod M)*3)
    rw [hf, map_add, map_mul, map_natCast, map_ofNat]
  · intro u v
    let i := large.symm u
    let j := large.symm v
    change v.val = u.val + 3 ↔ (sites i).1 = (sites j).1 ∧
      (small (sites j).2).val = (small (sites i).2).val + 3
    rw [hpos v, hpos u, edgeL, hsmall, hsmall, edgeS]
    change (i.1 = j.1 ∧ j.2.val = i.2.val + 1) ↔
      (f i.1).1 = (f j.1).1 ∧ (f i.1).2 = (f j.1).2 ∧ j.2.val = i.2.val + 1
    exact ⟨fun h => ⟨congrArg Prod.fst (congrArg f h.1),
      congrArg Prod.snd (congrArg f h.1), h.2⟩,
      fun h => ⟨f.injective (Prod.ext h.1 h.2.1), h.2.2⟩⟩

/-- Reduction to the radical is projection from disjoint copies of the smaller graph.
The labels of the copies are chosen on path starts and extended along each path. -/
theorem graph_lift {M r : ℕ} [NeZero M] [NeZero r]
    (h15 : 15 ∣ M) (hr : r = ∏ p ∈ M.primeFactors, p) (hd : r ∣ M) :
    ∃ e : Vertex M ≃ Fin (M/r) × Vertex r,
      (∀ u, (e u).2.val = ZMod.castHom hd (ZMod r) u.val) ∧
      ∀ u v, v.val = u.val + 3 ↔
        (e u).1 = (e v).1 ∧ (e v).2.val = (e u).2.val + 3 := by
  obtain ⟨f, hf, hlen⟩ := start_lift hr hd
  have hr15 : 15 ∣ r := by rw [hr]; exact rad_mult15 h15
  exact graph_of_starts h15 hr15 hd f hf hlen

end Wheel

namespace Wheel

private theorem pf105 : Nat.primeFactors 105 = {3,5,7} := by
  rw [show 105 = (3 * (5 * 7) : ℕ) by rfl,
    Nat.primeFactors_mul (by decide) (by decide),
    Nat.primeFactors_mul (by decide) (by decide),
    (by decide : Nat.Prime 3).primeFactors,
    (by decide : Nat.Prime 5).primeFactors,
    (by decide : Nat.Prime 7).primeFactors]
  decide

private theorem pf735 : Nat.primeFactors 735 = {3,5,7} := by
  rw [show 735 = (105 * 7 : ℕ) by rfl, Nat.primeFactors_mul (by decide) (by decide),
    pf105, (by decide : Nat.Prime 7).primeFactors]
  decide

theorem counts_105 : V 105 = 15 ∧ E 105 = 6 ∧ T 105 = 1 := by
  simp only [V, E, T, formula, pf105, Finset.prod_insert (by decide : 3 ∉ ({5,7} : Finset ℕ)),
    Finset.prod_insert (by decide : 5 ∉ ({7} : Finset ℕ)), Finset.prod_singleton]
  decide

theorem rad_735 : (∏ p ∈ Nat.primeFactors 735, p) = 105 := by
  rw [pf735]
  norm_num

theorem examples : (center 105, paired 105, T 105) = (5, 4, 1) ∧
    (center 735, paired 735, T 735) = (35, 28, 7) := by
  simp only [center, paired, V, E, T, formula, pf105, pf735,
    Finset.prod_insert (by decide : 3 ∉ ({5,7} : Finset ℕ)),
    Finset.prod_insert (by decide : 5 ∉ ({7} : Finset ℕ)), Finset.prod_singleton]
  decide

end Wheel

#print axioms Wheel.cap
#print axioms Wheel.prime_power_count
#print axioms Wheel.survivors_formula
#print axioms Wheel.index_paths
#print axioms Wheel.count_identities
#print axioms Wheel.one_poly
#print axioms Wheel.two_poly
#print axioms Wheel.three_poly
#print axioms Wheel.len_cases
#print axioms Wheel.group_paths
#print axioms Wheel.charpoly_paths
#print axioms Wheel.multiplicity_poly
#print axioms Wheel.rad_nezero
#print axioms Wheel.rad_mult15
#print axioms Wheel.formula_lift
#print axioms Wheel.component_counts
#print axioms Wheel.characteristic
#print axioms Wheel.multiplicity
#print axioms Wheel.accounts_for_all
#print axioms Wheel.characteristic_lift
#print axioms Wheel.multiplicity_lift
#print axioms Wheel.start_lift
#print axioms Wheel.graph_lift
#print axioms Wheel.counts_105
#print axioms Wheel.rad_735
#print axioms Wheel.examples
