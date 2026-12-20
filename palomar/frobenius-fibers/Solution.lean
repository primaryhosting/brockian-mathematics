module
public import Mathlib
@[expose] public section

/-!
# RL-TGFQ-01 • Ordered Frobenius tuples and polynomial von Mangoldt weights
Riemann Lab, 20 December 2026. Arithmetic portion of Lichtman's comparison,
https://hexagonmath.org/2612.01398v1, pp. 2–3. Positive tuple length is n+1.
The argument includes repeated coordinates. No cohomological trace formula,
asymptotic error estimate or twin-prime conclusion is assumed or proved here.
-/

namespace RiemannLab

def ClosedChain {α : Type*} (f : α → α) (n : ℕ) (v : Fin (n+1) → α) : Prop :=
  (∀ i : Fin n, v i.succ = f (v i.castSucc)) ∧
    f (v (Fin.last n)) = v 0

theorem chain_coordinates {α : Type*} (f : α → α) (n : ℕ)
    (v : Fin (n+1) → α) (h : ClosedChain f n v) :
    ∀ i : Fin (n+1), v i = (f^[i.val]) (v 0) := by
  intro i
  induction i using Fin.induction with
  | zero => rfl
  | succ i ih =>
    rw [h.1 i, ih]
    exact (Function.iterate_succ_apply' f i.val (v 0)).symm

theorem chain_seed_fixed {α : Type*} (f : α → α) (n : ℕ)
    (v : Fin (n+1) → α) (h : ClosedChain f n v) :
    (f^[n+1]) (v 0) = v 0 := by
  have hl := chain_coordinates f n v h (Fin.last n)
  change v (Fin.last n) = (f^[n]) (v 0) at hl
  rw [Function.iterate_succ_apply', ← hl]
  exact h.2

theorem iterates_closed_chain {α : Type*} (f : α → α) (n : ℕ)
    (x : α) (h : (f^[n+1]) x = x) :
    ClosedChain f n (fun i => (f^[i.val]) x) := by
  constructor
  · intro i
    exact Function.iterate_succ_apply' f i.val x
  · simpa only [Fin.val_last, Fin.val_zero, Function.iterate_zero, id_eq,
      Function.iterate_succ_apply'] using h

def closedChainEquiv {α : Type*} (f : α → α) (n : ℕ) :
    {v : Fin (n+1) → α // ClosedChain f n v} ≃
      {x : α // (f^[n+1]) x = x} where
  toFun v := ⟨v.val 0, chain_seed_fixed f n v.val v.property⟩
  invFun x := ⟨fun i => (f^[i.val]) x.val, iterates_closed_chain f n x.val x.property⟩
  left_inv v := by
    apply Subtype.ext
    funext i
    exact (chain_coordinates f n v.val v.property i).symm
  right_inv x := by
    apply Subtype.ext
    rfl

theorem closedChain_card {α : Type*} (f : α → α) (n : ℕ) :
    Nat.card {v : Fin (n+1) → α // ClosedChain f n v} =
      Nat.card {x : α // (f^[n+1]) x = x} :=
  Nat.card_congr (closedChainEquiv f n)


/-- Restrict the abstract cycle bijection to any tuple predicate. -/
def closedChainFiberEquiv {α : Type*} (f : α → α) (n : ℕ)
    (P : (Fin (n+1) → α) → Prop) :
    {v : Fin (n+1) → α // ClosedChain f n v ∧ P v} ≃
      {x : α // (f^[n+1]) x = x ∧ P (fun i => (f^[i.val]) x)} where
  toFun v := ⟨v.val 0, chain_seed_fixed f n v.val v.property.1, by
    have h : (fun i : Fin (n+1) => (f^[i.val]) (v.val 0)) = v.val :=
      funext (fun i => (chain_coordinates f n v.val v.property.1 i).symm)
    rw [h]
    exact v.property.2⟩
  invFun x := ⟨fun i => (f^[i.val]) x.val,
    iterates_closed_chain f n x.val x.property.1, x.property.2⟩
  left_inv v := by
    apply Subtype.ext
    funext i
    exact (chain_coordinates f n v.val v.property.1 i).symm
  right_inv x := by
    apply Subtype.ext
    rfl

open Polynomial

/-- Fixed ordered root tuples, including repeated coordinates, can be counted
by seeds with the same orbit-product polynomial. No Frobenius/trace assumptions. -/
theorem orderedRootFiber_card {K : Type*} [Field K] (f : K → K) (n : ℕ)
    (F : Polynomial K) :
    Nat.card {v : Fin (n+1) → K // ClosedChain f n v ∧
      (∏ i : Fin (n+1), (X - C (v i))) = F} =
    Nat.card {x : K // (f^[n+1]) x = x ∧
      (∏ i : Fin (n+1), (X - C ((f^[i.val]) x))) = F} :=
  Nat.card_congr (closedChainFiberEquiv f n
    (fun v => (∏ i : Fin (n+1), (X - C (v i))) = F))


end RiemannLab

/-! Frobenius product with multiplicity over finite field extensions. -/
namespace RiemannLab
open Polynomial Module MulAction

variable (K : Type*) [Field K] [Fintype K] {L : Type*} [Field L] [Algebra K L] [Finite L]

omit [Fintype K] in
/-- The geometric conjugates are precisely the Galois orbit. -/
theorem galois_orbit_set (x : L) :
    orbit (L ≃ₐ[K] L) x = (minpoly K x).rootSet L := by
  ext y
  have hx : IsIntegral K x := .of_finite K x
  rw [← Normal.minpoly_eq_iff_mem_orbit L, eq_comm,
      minpoly.eq_iff_aeval_minpoly_eq_zero hx, Polynomial.mem_rootSet]
  exact (and_iff_right (minpoly.ne_zero hx)).symm

omit [Fintype K] in
/-- Each distinct conjugate appears once in the minimal polynomial. -/
theorem galois_orbit_product (x : L) [Fintype (orbit (L ≃ₐ[K] L) x)] :
    (∏ y : orbit (L ≃ₐ[K] L) x, (X - C (y.val : L))) =
      (minpoly K x).map (algebraMap K L) := by
  classical
  have hx : IsIntegral K x := .of_finite K x
  have hs : (minpoly K x).Separable := IsGalois.separable K x
  have nd : ((minpoly K x).aroots L).Nodup := nodup_roots hs.map
  let S := ((minpoly K x).aroots L).toFinset
  have he : orbit (L ≃ₐ[K] L) x = (S : Set L) := by
    rw [galois_orbit_set K, rootSet_def]
  let e : orbit (L ≃ₐ[K] L) x ≃ ↥S := Set.equivOfEq he
  calc
    _ = ∏ y : ↥S, (X - C (y.val : L)) := Fintype.prod_equiv e _ _ (by intro y; rfl)
    _ = ∏ y ∈ S, (X - C y) := Finset.prod_coe_sort S (fun y => X - C y)
    _ = _ := by
      rw [Finset.prod_eq_multiset_prod, show S.val = (minpoly K x).aroots L from
        (Multiset.toFinset_val _).trans (Multiset.dedup_eq_self.mpr nd)]
      exact ((IsGalois.splits K x).eq_prod_roots_of_monic ((minpoly.monic hx).map _)).symm

/-- The n automorphisms of a finite field extension repeat every conjugate
as many times as the size of the stabilizer. -/
theorem frobenius_orbit_product (x : L) :
    (∏ i : Fin (finrank K L), (X - C (((fun y : L => y ^ Fintype.card K)^[i.val]) x))) =
      (minpoly K x).map (algebraMap K L) ^ (finrank K L / (minpoly K x).natDegree) := by
  classical
  let := Fintype.ofFinite (orbit (L ≃ₐ[K] L) x)
  let := Fintype.ofFinite (stabilizer (L ≃ₐ[K] L) x)
  have hp := galois_orbit_product K x
  have hdegree : Fintype.card (orbit (L ≃ₐ[K] L) x) = (minpoly K x).natDegree := by
    have h := congrArg Polynomial.natDegree hp
    rw [natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C _), natDegree_map] at h
    simpa only [natDegree_X_sub_C, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] using h
  have hst : Fintype.card (stabilizer (L ≃ₐ[K] L) x) =
      finrank K L / (minpoly K x).natDegree := by
    apply Nat.eq_div_of_mul_eq_right (minpoly.natDegree_pos (IsIntegral.of_finite K x)).ne'
    rw [← hdegree, card_orbit_mul_card_stabilizer_eq_card_group, ← Nat.card_eq_fintype_card,
        IsGalois.card_aut_eq_finrank]
  let e : Fin (finrank K L) ≃ (L ≃ₐ[K] L) :=
    Equiv.ofBijective _ (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow K L)
  calc
    _ = ∏ g : (L ≃ₐ[K] L), (X - C (g x)) := by
      apply Fintype.prod_equiv e
      intro i
      change _ = X - C (((FiniteField.frobeniusAlgEquivOfAlgebraic K L) ^ i.val) x)
      rw [AlgEquiv.coe_pow, FiniteField.coe_frobeniusAlgEquivOfAlgebraic]
    _ = ∏ t : orbit (L ≃ₐ[K] L) x × stabilizer (L ≃ₐ[K] L) x, (X - C (t.1.val : L)) :=
      Fintype.prod_equiv (orbitProdStabilizerEquivGroup (L ≃ₐ[K] L) x).symm _ _ (by intro g; rfl)
    _ = _ := by
      rw [Fintype.prod_prod_type]
      simp only [Finset.prod_const, Finset.card_univ, Finset.prod_pow, hp, hst]
end RiemannLab

namespace RiemannLab
open Polynomial Module MulAction
variable (K : Type*) [Field K] [Fintype K] {L : Type*} [Field L] [Algebra K L] [Finite L]

theorem frobenius_iterate_finrank (x : L) :
    ((fun y : L => y ^ Fintype.card K)^[finrank K L]) x = x := by
  rw [← FiniteField.coe_frobeniusAlgEquivOfAlgebraic K L, ← AlgEquiv.coe_pow,
      ← IsGalois.card_aut_eq_finrank, pow_card_eq_one']
  rfl

omit [Fintype K] in
theorem minpoly_degree_dvd_finrank (x : L) :
    (minpoly K x).natDegree ∣ finrank K L := by
  rw [← IntermediateField.adjoin.finrank (IsIntegral.of_finite K x)]
  exact ⟨_, (Module.finrank_mul_finrank K (IntermediateField.adjoin K {x}) L).symm⟩
end RiemannLab

/-! The prime-power and vanishing cases of the arithmetic fiber count.
The field L is a finite extension of K with degree m. -/
namespace RiemannLab

open Polynomial

section
variable (K L : Type*) [Field K] [Fintype K] [Field L] [Fintype L] [Algebra K L]

/-- Every irreducible polynomial whose degree divides the extension degree splits in L. -/
theorem splits_of_natDegree_dvd_finrank (P : Polynomial K)
    (hi : Irreducible P) (hd : P.natDegree ∣ Module.finrank K L) :
    (P.map (algebraMap K L)).Splits := by
  have hh := Polynomial.map_dvd (algebraMap K L)
    (hi.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mp hd)
  have hcard : Nat.card K ^ Module.finrank K L = Fintype.card L := by
    rw [Nat.card_eq_fintype_card]
    exact Module.card_eq_pow_finrank.symm
  rw [hcard, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X] at hh
  have hg : (X ^ Fintype.card L - X : Polynomial L).Splits := by
    rw [Polynomial.splits_iff_card_roots, FiniteField.roots_X_pow_card_sub_X,
      Polynomial.natDegree_X_pow_sub_X Fintype.one_lt_card]
    simp
  exact hg.of_dvd (Polynomial.X_pow_sub_X_ne_zero Fintype.one_lt_card) hh

/-- A monic irreducible P contributes exactly deg P seeds for each positive
power of total degree m, including powers with repeated roots. -/
theorem minpolyPowerFiber_card_primePower {m : ℕ} (hm : Module.finrank K L = m)
    (P : Polynomial K) (a : ℕ) (hP : P.Monic) (hi : Irreducible P)
    (ha : 0 < a) (hd : (P ^ a).natDegree = m) :
    Nat.card {x : L // minpoly K x ^ (m / (minpoly K x).natDegree) = P ^ a} =
      P.natDegree := by
  classical
  rw [Polynomial.natDegree_pow] at hd
  have hs := splits_of_natDegree_dvd_finrank K L P hi
    (by rw [hm, ← hd]; exact dvd_mul_left _ _)
  have hiff (x : L) :
      minpoly K x ^ (m / (minpoly K x).natDegree) = P ^ a ↔ x ∈ P.rootSet L := by
    rw [Polynomial.mem_rootSet]
    constructor
    · intro he
      have hpos : 0 < m / (minpoly K x).natDegree :=
        Nat.div_pos (hm ▸ minpoly.natDegree_le (A := K) x)
          (minpoly.natDegree_pos (IsIntegral.of_finite K x))
      have hev := congrArg (Polynomial.aeval x) he
      rw [map_pow, map_pow, minpoly.aeval, zero_pow hpos.ne'] at hev
      exact ⟨hi.ne_zero, (pow_eq_zero_iff ha.ne').mp hev.symm⟩
    · rintro ⟨_, hx⟩
      have hmin := minpoly.eq_of_irreducible_of_monic hi hx hP
      have hp : 0 < P.natDegree := by
        rw [hmin]
        exact minpoly.natDegree_pos (IsIntegral.of_finite K x)
      rw [← hmin, ← hd, Nat.mul_div_cancel a hp]
  calc
    _ = Nat.card (P.rootSet L) := Nat.card_congr (Equiv.subtypeEquivRight hiff)
    _ = P.natDegree := by
      rw [Nat.card_eq_fintype_card]
      exact Polynomial.card_rootSet_eq_natDegree (PerfectField.separable_of_irreducible hi) hs

omit [Fintype K] in
/-- A polynomial outside the support of the von Mangoldt weight has no seeds. -/
theorem minpolyPowerFiber_card_other {m : ℕ} (hm : Module.finrank K L = m)
    (F : Polynomial K)
    (hF : ¬ ∃ (P : Polynomial K) (a : ℕ), P.Monic ∧ Irreducible P ∧ 0 < a ∧ F = P ^ a) :
    Nat.card {x : L // minpoly K x ^ (m / (minpoly K x).natDegree) = F} = 0 := by
  have : IsEmpty {x : L // minpoly K x ^ (m / (minpoly K x).natDegree) = F} := by
    constructor
    rintro ⟨x, hx⟩
    have hint := IsIntegral.of_finite K x
    exact hF ⟨minpoly K x, _, minpoly.monic hint, minpoly.irreducible hint,
      Nat.div_pos (hm ▸ minpoly.natDegree_le (A := K) x) (minpoly.natDegree_pos hint), hx.symm⟩
  simp

end

section
variable (K : Type*) [Field K]

/-- Degree-normalized polynomial von Mangoldt weight, including the repeated
prime-power cases. Defined over the base field, independently of L. -/
noncomputable def seedLambda (F : Polynomial K) : ℕ := by
  classical
  exact if h : ∃ (P : Polynomial K) (a : ℕ), P.Monic ∧ Irreducible P ∧
      0 < a ∧ F = P ^ a then (Classical.choose h).natDegree else 0

theorem seedLambda_power (P : Polynomial K) (a : ℕ)
    (hP : P.Monic) (hi : Irreducible P) (ha : 0 < a) :
    seedLambda K (P ^ a) = P.natDegree := by
  classical
  have hx : ∃ (Q : Polynomial K) (b : ℕ), Q.Monic ∧ Irreducible Q ∧
      0 < b ∧ P ^ a = Q ^ b := ⟨P, a, hP, hi, ha, rfl⟩
  unfold seedLambda
  rw [dite_eq_left hx]
  let Q := Classical.choose hx
  obtain ⟨b, hQ, hqi, hb, he⟩ := Classical.choose_spec hx
  have hPQ : P ∣ Q := hi.prime.dvd_of_dvd_pow (n := b)
    (by rw [← he]; exact dvd_pow_self _ ha.ne')
  have hQP : Q ∣ P := hqi.prime.dvd_of_dvd_pow (n := a)
    (by change Q ∣ P ^ a; rw [he]; exact dvd_pow_self _ hb.ne')
  exact (natDegree_le_of_dvd hQP hP.ne_zero).antisymm (natDegree_le_of_dvd hPQ hQ.ne_zero)

theorem seedLambda_other (F : Polynomial K)
    (hF : ¬ ∃ (P : Polynomial K) (a : ℕ), P.Monic ∧ Irreducible P ∧ 0 < a ∧ F = P ^ a) :
    seedLambda K F = 0 := by
  classical
  unfold seedLambda
  rw [dite_eq_right hF]

end

/-- The number of seeds of a prescribed orbit polynomial is exactly its
polynomial von Mangoldt weight. -/
theorem minpolyPowerFiber_card (K L : Type*) [Field K] [Fintype K]
    [Field L] [Fintype L] [Algebra K L] {m : ℕ} (hm : Module.finrank K L = m)
    (F : Polynomial K) (hdeg : F.natDegree = m) :
    Nat.card {x : L // minpoly K x ^ (m / (minpoly K x).natDegree) = F} =
      seedLambda K F := by
  by_cases h : ∃ (P : Polynomial K) (a : ℕ), P.Monic ∧ Irreducible P ∧
      0 < a ∧ F = P ^ a
  · obtain ⟨P, a, hP, hi, ha, rfl⟩ := h
    rw [seedLambda_power K P a hP hi ha]
    exact minpolyPowerFiber_card_primePower K L hm P a hP hi ha hdeg
  · rw [seedLambda_other K F h]
    exact minpolyPowerFiber_card_other K L hm F h

end RiemannLab

namespace RiemannLab
open Polynomial
noncomputable def monicList (K : Type*) [Field K] [Fintype K] (n : ℕ) : Finset (Polynomial K) := by
  classical
  letI : Fintype {F : Polynomial K // F.Monic ∧ F.natDegree = n} :=
    Fintype.ofEquiv (Fin n → K) ((Polynomial.monicEquivDegreeLT (R := K) n).trans (Polynomial.degreeLTEquiv K n).toEquiv).symm
  exact Finset.univ.image (fun F : {F : Polynomial K // F.Monic ∧ F.natDegree = n} => F.val)
theorem mem_monicList (K : Type*) [Field K] [Fintype K] (n : ℕ) (F : Polynomial K) :
    F ∈ monicList K n ↔ F.Monic ∧ F.natDegree = n := by
  classical
  unfold monicList
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨by rintro ⟨x, rfl⟩; exact x.property, fun h => ⟨⟨F,h⟩,rfl⟩⟩
end RiemannLab

namespace RiemannLab

open Polynomial IntermediateField

/-- The supports of all the disjoint polynomial fibers cover the whole extension. -/
theorem sum_seedLambda_of_extension (K L : Type*) [Field K] [Fintype K]
    [Field L] [Fintype L] [Algebra K L] {m : ℕ} (hm : Module.finrank K L = m)
    (T : Finset (Polynomial K))
    (hT : ∀ F : Polynomial K, F ∈ T ↔ F.Monic ∧ F.natDegree = m) :
    ∑ F ∈ T, seedLambda K F = Fintype.card K ^ m := by
  classical
  let g : L → Polynomial K := fun x => minpoly K x ^ (m / (minpoly K x).natDegree)
  have hmap : Set.MapsTo g ↑(Finset.univ : Finset L) ↑T := by
    intro x _
    apply (hT (g x)).mpr
    have hi := IsIntegral.of_finite K x
    have hd : (minpoly K x).natDegree ∣ m := by
      rw [← IntermediateField.adjoin.finrank hi, ← hm]
      exact ⟨Module.finrank K⟮x⟯ L, (Module.finrank_mul_finrank K K⟮x⟯ L).symm⟩
    exact ⟨(minpoly.monic hi).pow _, (natDegree_pow _ _).trans (Nat.div_mul_cancel hd)⟩
  calc
    _ = ∑ F ∈ T, (Finset.univ.filter (fun x : L => g x = F)).card := by
      refine Finset.sum_congr rfl ?_
      intro F hF
      rw [← minpolyPowerFiber_card K L hm F ((hT F).mp hF).2,
        Nat.card_eq_fintype_card, Fintype.card_subtype]
    _ = (Finset.univ : Finset L).card := (Finset.card_eq_sum_card_fiberwise hmap).symm
    _ = _ := by
      rw [Finset.card_univ, ← hm]
      exact Module.card_eq_pow_finrank

/-- Every finite field has an extension of each positive degree. -/
theorem sum_seedLambda_of_mem (K : Type*) [Field K] [Fintype K]
    (m : ℕ) (hm : 0 < m) (T : Finset (Polynomial K))
    (hT : ∀ F : Polynomial K, F ∈ T ↔ F.Monic ∧ F.natDegree = m) :
    ∑ F ∈ T, seedLambda K F = Fintype.card K ^ m := by
  have : NeZero m := ⟨hm.ne'⟩
  have : Fact (Nat.Prime (ringChar K)) := ⟨CharP.char_is_prime K (ringChar K)⟩
  let : Fintype (FiniteField.Extension K (ringChar K) m) := Fintype.ofFinite _
  exact sum_seedLambda_of_extension K (FiniteField.Extension K (ringChar K) m)
    (FiniteField.finrank_extension K (ringChar K) m) T hT

/-- Exact mass of the polynomial von Mangoldt weight on monics of positive degree. -/
theorem sum_seedLambda (K : Type*) [Field K] [Fintype K] (m : ℕ) (hm : 0 < m) :
    ∑ F ∈ monicList K m, seedLambda K F = Fintype.card K ^ m :=
  sum_seedLambda_of_mem K m hm (monicList K m) (mem_monicList K m)


end RiemannLab

namespace RiemannLab
open Polynomial

theorem iterateQ (q : ℕ) {A : Type*} [Field A] (x : A) (n : ℕ) :
    ((fun y : A => y ^ q)^[n]) x = x ^ (q ^ n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', ih, pow_succ q, pow_mul]

/-- All solutions of y^|L| = y in a larger field come from L. -/
theorem fixed_range {L Ω : Type*} [Field L] [Fintype L] [Field Ω]
    (j : L →+* Ω) (y : Ω) (hy : y ^ Fintype.card L = y) : ∃ x : L, j x = y := by
  classical
  have hs : (X ^ Fintype.card L - X : L[X]).Splits := by
    rw [splits_iff_card_roots, FiniteField.roots_X_pow_card_sub_X,
      natDegree_X_pow_sub_X Fintype.one_lt_card]
    simp
  have he : (X ^ Fintype.card L - X : L[X]) = ∏ x : L, (X - C x) := by
    rw [Finset.prod_eq_multiset_prod, ← FiniteField.roots_X_pow_card_sub_X]
    exact hs.eq_prod_roots_of_monic (by apply Polynomial.monic_X_pow_sub; simpa using (Fintype.one_lt_card : 1 < Fintype.card L))
  have he' := congrArg (fun p : L[X] => (p.map j).eval y) he
  simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_pow,
    Polynomial.map_prod, Polynomial.map_C, eval_prod, eval_sub, eval_X, eval_pow, eval_C,
    hy, sub_self] at he'
  obtain ⟨x, _, hx⟩ := Finset.prod_eq_zero_iff.mp he'.symm
  exact ⟨x, (sub_eq_zero.mp hx).symm⟩

end RiemannLab

namespace RiemannLab
open Polynomial
noncomputable section

variable (K L Ω : Type*) [Field K] [Fintype K] [Field L] [Fintype L]
    [Field Ω] [Algebra K L] [Algebra K Ω]

/-- Geometric points of a polynomial fiber subject to the Frobenius cycle. -/
abbrev TwistedFiber (n : ℕ) (F : K[X]) :=
  {v : Fin (n+1) → Ω // ClosedChain (fun y : Ω => y ^ Fintype.card K) n v ∧
      (∏ i : Fin (n+1), (X - C (v i))) = F.map (algebraMap K Ω)}

/-- Embedding a full degree-(n+1) extension in Ω captures all possible seeds. -/
def seedToFiber {n : ℕ} (hm : Module.finrank K L = n+1)
    (j : L →ₐ[K] Ω) (F : K[X]) :
    {x : L // minpoly K x ^ ((n+1) / (minpoly K x).natDegree) = F} ≃
      TwistedFiber K Ω n F := by
  let f : Ω → Ω := fun y => y ^ Fintype.card K
  let P : (Fin (n+1) → Ω) → Prop := fun v =>
      (∏ i : Fin (n+1), (X - C (v i))) = F.map (algebraMap K Ω)
  refine Equiv.trans ?_ (closedChainFiberEquiv f n P).symm
  have lift_iter (x : L) (m : ℕ) :
      (f^[m]) (j x) = j (((fun y : L => y ^ Fintype.card K)^[m]) x) := by
    unfold f
    rw [iterateQ, iterateQ, map_pow]
  have hc : (j : L →+* Ω).comp (algebraMap K L) = algebraMap K Ω := by
    ext a
    exact j.commutes a
  have hiff (x : L) : minpoly K x ^ ((n+1) / (minpoly K x).natDegree) = F ↔
      (f^[n+1]) (j x) = j x ∧ P (fun i => (f^[i.val]) (j x)) := by
    have ht := frobenius_iterate_finrank K x
    have hp := frobenius_orbit_product K x
    rw [hm] at ht hp
    rw [and_iff_right ((lift_iter x (n+1)).trans (congrArg j ht))]
    unfold P
    simp only [lift_iter]
    have hprod := congrArg (Polynomial.map j.toRingHom) hp
    simp only [Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X,
      Polynomial.map_C, Polynomial.map_pow, Polynomial.map_map, hc,
      AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom] at hprod
    rw [hprod, ← Polynomial.map_pow,
      (Polynomial.map_injective (algebraMap K Ω) (algebraMap K Ω).injective).eq_iff]
  refine Equiv.ofBijective (fun x => ⟨j x.val, (hiff x.val).mp x.property⟩) ⟨?_, ?_⟩
  · intro x y h
    exact Subtype.ext (j.injective (congrArg Subtype.val h))
  · rintro ⟨y, hy, hP⟩
    have hcard : Fintype.card L = Fintype.card K ^ (n+1) := by
      rw [← hm]
      exact Module.card_eq_pow_finrank
    have hfix : y ^ Fintype.card L = y := by
      rw [hcard, ← iterateQ]
      exact hy
    obtain ⟨x, hx⟩ := fixed_range j.toRingHom y hfix
    change j x = y at hx
    subst y
    exact ⟨⟨x, (hiff x).mpr ⟨hy, hP⟩⟩, rfl⟩

/-- A full finite extension suffices, even when the ambient field is infinite. -/
theorem twistedFiber_of_embedding {n : ℕ} (hm : Module.finrank K L = n+1)
    (j : L →ₐ[K] Ω) (F : K[X]) (hd : F.natDegree = n+1) :
    Finite (TwistedFiber K Ω n F) ∧ Nat.card (TwistedFiber K Ω n F) = seedLambda K F := by
  let e := seedToFiber K L Ω hm j F
  exact ⟨Finite.of_equiv _ e, (Nat.card_congr e.symm).trans
    (minpolyPowerFiber_card K L hm F hd)⟩

theorem twistedFiber_finiteField {n : ℕ} (hm : Module.finrank K L = n+1)
    (F : K[X]) (hd : F.natDegree = n+1) :
    Nat.card (TwistedFiber K L n F) = seedLambda K F :=
  (twistedFiber_of_embedding K L L hm (AlgHom.id K L) F hd).2

/-- RL-01. Every positive degree, every finite base field and every
algebraically closed overfield. Finiteness is explicit to rule out card artifacts. -/
theorem twistedFiber_card [IsAlgClosed Ω] {n : ℕ} (F : K[X])
    (hd : F.natDegree = n+1) :
    Finite (TwistedFiber K Ω n F) ∧ Nat.card (TwistedFiber K Ω n F) = seedLambda K F := by
  let : CharP K (ringChar K) := ringChar.charP K
  let : Fact (Nat.Prime (ringChar K)) := ⟨CharP.char_is_prime K _⟩
  let E := FiniteField.Extension K (ringChar K) (n+1)
  let : Fintype E := Fintype.ofFinite _
  have hm : Module.finrank K E = n+1 := FiniteField.finrank_extension K (ringChar K) (n+1)
  exact twistedFiber_of_embedding K E Ω hm IsAlgClosed.lift F hd

end
end RiemannLab

namespace RiemannLab

/-- Moving slot i to slot i+1 is a single cycle, also for the singleton. -/
theorem right_rotation_cycle (n : ℕ) :
    (finRotate (n+1)).IsCycleOn Set.univ := by
  have h (i : Fin (n+1)) : (finRotate (n+1)).SameCycle 0 i := by
    induction i using Fin.induction with
    | zero => exact Equiv.Perm.SameCycle.rfl
    | succ i ih =>
      have hr : finRotate (n+1) i.castSucc = i.succ := finRotate_of_lt i.isLt
      rw [← hr]
      exact ih.apply_right
  exact ⟨Set.bijOn_univ.mpr (finRotate (n+1)).bijective, fun i _ j _ => (h i).symm.trans (h j)⟩

variable (K : Type*) [Field K] [Fintype K] {Ω : Type*} [Field Ω] [Algebra K Ω]

/-- Apply the Q-power Frobenius and move each entry one position to the right.
The value at the new index i is taken from its predecessor. -/
def twistedFrobenius (n : ℕ) (v : Fin (n+1) → Ω) : Fin (n+1) → Ω :=
  fun i => FiniteField.frobeniusAlgHom K Ω (v ((finRotate (n+1)).symm i))

theorem closedChain_iff_twistedFrobenius_fixed (n : ℕ) (v : Fin (n+1) → Ω) :
    ClosedChain (fun y : Ω => y ^ Fintype.card K) n v ↔
      twistedFrobenius K n v = v := by
  have hr (i : Fin n) : finRotate (n+1) i.castSucc = i.succ := finRotate_of_lt i.isLt
  have hm : twistedFrobenius K n v = v ↔
      ∀ i : Fin (n+1), v i ^ Fintype.card K = v (finRotate (n+1) i) := by
    constructor
    · intro h i
      simpa only [twistedFrobenius, Equiv.symm_apply_apply, FiniteField.frobeniusAlgHom_apply]
        using congrFun h (finRotate (n+1) i)
    · intro h
      funext i
      simpa only [twistedFrobenius, Equiv.apply_symm_apply, FiniteField.frobeniusAlgHom_apply]
        using h ((finRotate (n+1)).symm i)
  rw [hm]
  constructor
  · intro h i
    induction i using Fin.lastCases with
    | last => rw [finRotate_last]; exact h.2
    | cast i => rw [hr]; exact (h.1 i).symm
  · intro h
    exact ⟨fun i => by simpa only [hr] using (h i.castSucc).symm,
      by simpa only [finRotate_last] using h (Fin.last n)⟩

open Polynomial

/-- The twist sends any ordered factorization of a polynomial over K to
another ordered factorization of the same polynomial, including multiplicities. -/
theorem twistedFrobenius_preserves_fiber (n : ℕ) (v : Fin (n+1) → Ω) (F : K[X])
    (hv : (∏ i, (X - C (v i))) = F.map (algebraMap K Ω)) :
    (∏ i, (X - C (twistedFrobenius K n v i))) = F.map (algebraMap K Ω) := by
  let φ := FiniteField.frobeniusAlgHom K Ω
  calc
    _ = (∏ i, (X - C (v i))).map (φ : Ω →+* Ω) := by
      rw [Polynomial.map_prod]
      apply Fintype.prod_equiv (finRotate (n+1)).symm
      intro i
      rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
      rfl
    _ = _ := by rw [hv, Polynomial.map_map, AlgHom.comp_algebraMap]

end RiemannLab

namespace RiemannLab
open Polynomial UniqueFactorizationMonoid

section
variable (K : Type*) [Field K]

/-- Distinct monic irreducible divisors, each counted once. -/
noncomputable def distinctPrimes (F : Polynomial K) : Finset (Polynomial K) := by
  classical
  exact (normalizedFactors F).toFinset

theorem mem_distinctPrimes (F P : Polynomial K) (hF : F ≠ 0) :
    P ∈ distinctPrimes K F ↔ P.Monic ∧ Irreducible P ∧ P ∣ F := by
  classical
  unfold distinctPrimes
  rw [Multiset.mem_toFinset, mem_normalizedFactors_iff' hF]
  constructor
  · rintro ⟨hi, hn, hd⟩
    exact ⟨hn ▸ monic_normalize hi.ne_zero, hi, hd⟩
  · rintro ⟨hp, hi, hd⟩
    exact ⟨hi, hp.normalize_eq_self, hd⟩

/-- If F is not a prime power, every factor of F has a distinct companion. -/
theorem exists_other_distinctPrime (F P : Polynomial K) (hF : F.Monic)
    (hn : ¬ ∃ (Q : Polynomial K) (a : ℕ), Q.Monic ∧ Irreducible Q ∧ 0 < a ∧ F = Q ^ a)
    (hP : P ∈ distinctPrimes K F) : ∃ Q ∈ distinctPrimes K F, Q ≠ P := by
  classical
  obtain ⟨hp, hi, _⟩ := (mem_distinctPrimes K F P hF.ne_zero).mp hP
  by_contra! hs
  unfold distinctPrimes at hs hP
  have hm : P ∈ normalizedFactors F := Multiset.mem_toFinset.mp hP
  have ha := Multiset.card_pos_iff_exists_mem.mpr ⟨P, hm⟩
  have he : normalizedFactors F = Multiset.replicate (normalizedFactors F).card P :=
    Multiset.eq_replicate_of_mem fun Q hQ => hs Q (Multiset.mem_toFinset.mpr hQ)
  apply hn
  refine ⟨P, _, hp, hi, ha, ?_⟩
  have hx := prod_normalizedFactors hF.ne_zero
  rw [he, Multiset.prod_replicate] at hx
  have hh := normalize_eq_normalize hx.dvd hx.symm.dvd
  rwa [(hp.pow _).normalize_eq_self, hF.normalize_eq_self, eq_comm] at hh

/-- The derivative at one of the finite Euler product is minus the
degree-normalized von Mangoldt weight, including the constant monic. -/
theorem eval_derivative_distinctPrimes (F : Polynomial K) (hF : F.Monic) :
    eval (1 : ℂ) (derivative (∏ P ∈ distinctPrimes K F,
      (1 - (X : ℂ[X]) ^ P.natDegree))) = -(seedLambda K F : ℂ) := by
  classical
  by_cases h : ∃ (P : Polynomial K) (a : ℕ), P.Monic ∧ Irreducible P ∧
      0 < a ∧ F = P ^ a
  · obtain ⟨P, a, hp, hi, ha, rfl⟩ := h
    rw [seedLambda_power K P a hp hi ha]
    unfold distinctPrimes
    rw [normalizedFactors_pow, normalizedFactors_irreducible hi, hp.normalize_eq_self,
      Multiset.nsmul_singleton, Multiset.toFinset_replicate, ite_eq_right ha.ne',
      Finset.prod_singleton, derivative_sub, derivative_one, derivative_X_pow]
    simp
  · rw [seedLambda_other K F h, Nat.cast_zero, neg_zero, derivative_prod_finset, eval_finsetSum]
    refine Finset.sum_eq_zero ?_
    intro P hP
    obtain ⟨Q, hQ, hne⟩ := exists_other_distinctPrime K F P hF h hP
    rw [eval_mul, eval_prod]
    exact mul_eq_zero_of_left (Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hne, hQ⟩)
      (by simp)) _

end
end RiemannLab

namespace RiemannLab
open Polynomial
section
variable (K : Type*) [Field K] [Fintype K]

/-- All monic polynomials in a residue class, with no coprimality restriction. -/
noncomputable def residueMonics (m : ℕ) (g a : K[X]) : Finset K[X] := by
  classical
  exact (monicList K m).filter (fun F => g ∣ F - a)

theorem mem_residueMonics (m : ℕ) (g a F : K[X]) :
    F ∈ residueMonics K m g a ↔ (F.Monic ∧ F.natDegree = m) ∧ g ∣ F - a := by
  classical
  unfold residueMonics
  rw [Finset.mem_filter, mem_monicList]

variable (Ω : Type*) [Field Ω] [Algebra K Ω]

abbrev GeometricFixedFiber (n : ℕ) (F : K[X]) :=
  {v : Fin (n+1) → Ω // twistedFrobenius K n v = v ∧
    (∏ i, (X - C (v i))) = F.map (algebraMap K Ω)}

abbrev ResidueFixedPoints (n : ℕ) (g a : K[X]) :=
  Σ F : ↥(residueMonics K (n+1) g a), GeometricFixedFiber K Ω n F.val

variable [IsAlgClosed Ω]

theorem geometricFixedFiber_card {n : ℕ} (F : K[X]) (hd : F.natDegree = n+1) :
    Finite (GeometricFixedFiber K Ω n F) ∧
    Nat.card (GeometricFixedFiber K Ω n F) = seedLambda K F := by
  obtain ⟨hf, hc⟩ := twistedFiber_card K Ω F hd
  let e : TwistedFiber K Ω n F ≃ GeometricFixedFiber K Ω n F :=
    Equiv.subtypeEquivRight fun v =>
      and_congr_left' (closedChain_iff_twistedFrobenius_fixed K n v)
  exact ⟨Finite.of_equiv _ e, (Nat.card_congr e.symm).trans hc⟩

/-- Arithmetic point count for every residue, including nonunits. -/
theorem residueFixedPoints_card (n : ℕ) (g a : K[X]) :
    Finite (ResidueFixedPoints K Ω n g a) ∧
    Nat.card (ResidueFixedPoints K Ω n g a) =
      ∑ F ∈ residueMonics K (n+1) g a, seedLambda K F := by
  classical
  have hc (F : ↥(residueMonics K (n+1) g a)) :=
    geometricFixedFiber_card K Ω F.val ((mem_residueMonics K _ g a F.val).mp F.property).1.2
  let : ∀ F : ↥(residueMonics K (n+1) g a), Finite (GeometricFixedFiber K Ω n F.val) :=
    fun F => (hc F).1
  unfold ResidueFixedPoints
  refine ⟨inferInstance, ?_⟩
  rw [Nat.card_sigma, ← Finset.sum_coe_sort _ (seedLambda K)]
  exact Finset.sum_congr rfl fun F _ => (hc F).2

/-- Differentiating the finite sum of Euler products recovers the same count. -/
theorem residueFixedPoints_derivative (n : ℕ) (g a : K[X]) :
    eval (1 : ℂ) (derivative (∑ F ∈ residueMonics K (n+1) g a,
      ∏ P ∈ distinctPrimes K F, (1 - (X : ℂ[X]) ^ P.natDegree))) =
    -(Nat.card (ResidueFixedPoints K Ω n g a) : ℂ) := by
  rw [(residueFixedPoints_card K Ω n g a).2, derivative_sum, eval_finsetSum,
    Nat.cast_sum, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun F hF => eval_derivative_distinctPrimes K F
    ((mem_residueMonics K _ g a F).mp hF).1.1

end
end RiemannLab

/-! Axiom audit of the named results. -/
#print axioms RiemannLab.ClosedChain
#print axioms RiemannLab.chain_coordinates
#print axioms RiemannLab.chain_seed_fixed
#print axioms RiemannLab.iterates_closed_chain
#print axioms RiemannLab.closedChainEquiv
#print axioms RiemannLab.closedChain_card
#print axioms RiemannLab.closedChainFiberEquiv
#print axioms RiemannLab.orderedRootFiber_card
#print axioms RiemannLab.galois_orbit_set
#print axioms RiemannLab.galois_orbit_product
#print axioms RiemannLab.frobenius_orbit_product
#print axioms RiemannLab.frobenius_iterate_finrank
#print axioms RiemannLab.minpoly_degree_dvd_finrank
#print axioms RiemannLab.splits_of_natDegree_dvd_finrank
#print axioms RiemannLab.minpolyPowerFiber_card_primePower
#print axioms RiemannLab.minpolyPowerFiber_card_other
#print axioms RiemannLab.seedLambda
#print axioms RiemannLab.seedLambda_power
#print axioms RiemannLab.seedLambda_other
#print axioms RiemannLab.minpolyPowerFiber_card
#print axioms RiemannLab.monicList
#print axioms RiemannLab.mem_monicList
#print axioms RiemannLab.sum_seedLambda_of_extension
#print axioms RiemannLab.sum_seedLambda_of_mem
#print axioms RiemannLab.sum_seedLambda
#print axioms RiemannLab.iterateQ
#print axioms RiemannLab.fixed_range
#print axioms RiemannLab.TwistedFiber
#print axioms RiemannLab.seedToFiber
#print axioms RiemannLab.twistedFiber_of_embedding
#print axioms RiemannLab.twistedFiber_finiteField
#print axioms RiemannLab.twistedFiber_card
#print axioms RiemannLab.right_rotation_cycle
#print axioms RiemannLab.twistedFrobenius
#print axioms RiemannLab.closedChain_iff_twistedFrobenius_fixed
#print axioms RiemannLab.twistedFrobenius_preserves_fiber
#print axioms RiemannLab.distinctPrimes
#print axioms RiemannLab.mem_distinctPrimes
#print axioms RiemannLab.exists_other_distinctPrime
#print axioms RiemannLab.eval_derivative_distinctPrimes
#print axioms RiemannLab.residueMonics
#print axioms RiemannLab.mem_residueMonics
#print axioms RiemannLab.GeometricFixedFiber
#print axioms RiemannLab.ResidueFixedPoints
#print axioms RiemannLab.geometricFixedFiber_card
#print axioms RiemannLab.residueFixedPoints_card
#print axioms RiemannLab.residueFixedPoints_derivative
