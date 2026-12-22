module
public import PentagonPrimeModularRecovery
public import PentagonPrimeCycleReduction
public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.Algebra.Field.ZMod

@[expose] public section

/-!
# Modular uniqueness for the prime-cycle encoding

The coefficients of the outer polynomial below its leading coefficient are
multiples of the prime. The coefficient directly below the leading term,
divided by the prime, is nonzero modulo that prime. Under these conditions,
the homogeneous encoding modulo the square of the prime determines both
marked polynomials modulo the prime.
-/

open Polynomial
open PentagonPrimeModularRecovery
open PentagonPrimeCycleReduction
open scoped BigOperators

namespace PentagonPrimeFullRecovery

/-- Coefficientwise reduction of an integer polynomial modulo `m`. -/
noncomputable def reduce (m : ℕ) (f : ℤ[X]) : (ZMod m)[X] :=
  f.map (Int.castRingHom (ZMod m))

/-- Homogenization of the outer polynomial with leading term of degree `n + 1`. -/
noncomputable def encoding (n : ℕ) (c : ℤ) (coeff : ℕ → ℤ) (P Q : ℤ[X]) : ℤ[X] :=
  P ^ (n + 1) + C ((n + 1 : ℕ) : ℤ) * firstCorrection n c coeff P Q

private theorem reduce_zero_iff {m : ℕ} {f : ℤ[X]} :
    reduce m f = 0 ↔ C (m : ℤ) ∣ f := by
  rw [C_dvd_iff_dvd_coeff]
  constructor
  · intro h j
    have hj := congrArg (fun g : (ZMod m)[X] => g.coeff j) h
    simp only [reduce, coeff_map, coeff_zero] at hj
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd (f.coeff j) m).mp hj
  · intro h
    ext j
    simp only [reduce, coeff_map, coeff_zero]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd (f.coeff j) m).mpr (h j)

private theorem reduce_eq_iff {m : ℕ} {f g : ℤ[X]} :
    reduce m f = reduce m g ↔ C (m : ℤ) ∣ f - g := by
  rw [← reduce_zero_iff]
  simp [reduce, Polynomial.map_sub, sub_eq_zero]

private theorem map_correction {m n : ℕ} (c : ℤ) (a : ℕ → ℤ) (P Q : ℤ[X]) :
    reduce m (firstCorrection n c a P Q) =
      firstCorrection n (c : ZMod m) (fun i => (a i : ZMod m)) (reduce m P) (reduce m Q) := by
  simp [reduce, firstCorrection, Polynomial.map_sum]

private theorem prime_power_difference_dvd {p : ℕ} (hp : p.Prime) {P R : ℤ[X]}
    (hCong : C (p : ℤ) ∣ P - R) : C (p : ℤ) ^ 2 ∣ P ^ p - R ^ p := by
  obtain ⟨u, hu⟩ := hCong
  have hAdd : P = R + C (p : ℤ) * u := by rw [← hu]; ring
  obtain ⟨v, hv⟩ := exists_add_pow_prime_eq hp R (C (p : ℤ) * u)
  have hTerm : (C (p : ℤ) * u) ^ p =
      C (p : ℤ) ^ 2 * (C (p : ℤ) ^ (p - 2) * u ^ p) := by
    calc
      (C (p : ℤ) * u) ^ p = C (p : ℤ) ^ p * u ^ p := mul_pow _ _ _
      _ = _ := by rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hp.two_le]
  refine ⟨C (p : ℤ) ^ (p - 2) * u ^ p + R * u * v, ?_⟩
  rw [hAdd, hv, hTerm]
  have hCast : (p : ℤ[X]) = C (p : ℤ) := by simp
  rw [hCast]
  ring

/-- Reduction modulo `(n+1)^2` recovers both marked polynomials modulo `n+1`. -/
theorem reduction_injective {n : ℕ} (hp : (n + 1).Prime) {c : ℤ}
    (hc : (c : ZMod (n + 1)) ≠ 0) (a : ℕ → ℤ)
    {P Q R S : ℤ[X]}
    (hQ : (reduce (n + 1) Q).natDegree < (reduce (n + 1) P).natDegree)
    (hS : (reduce (n + 1) S).natDegree < (reduce (n + 1) R).natDegree)
    (hEqual : reduce ((n + 1)^2) (encoding n c a P Q) =
      reduce ((n + 1)^2) (encoding n c a R S)) :
    reduce (n + 1) P = reduce (n + 1) R ∧ reduce (n + 1) Q = reduce (n + 1) S := by
  have : Fact (n + 1).Prime := ⟨hp⟩
  let p := n + 1
  have hDivSquare : C (p : ℤ) ^ 2 ∣ encoding n c a P Q - encoding n c a R S := by
    simpa only [p, Nat.cast_pow, map_pow] using reduce_eq_iff.mp hEqual
  obtain ⟨v, hv⟩ := hDivSquare
  have hDivPrime : C (p : ℤ) ∣ encoding n c a P Q - encoding n c a R S := by
    refine ⟨C (p : ℤ) * v, ?_⟩
    rw [hv]
    ring
  have hEncodedModPrime := reduce_eq_iff.mpr hDivPrime
  have hEncode (T U : ℤ[X]) : reduce p (encoding n c a T U) = (reduce p T) ^ p := by
    change (T ^ p + C (p : ℤ) * firstCorrection n c a T U).map _ = _
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C]
    have hCast : (Int.castRingHom (ZMod p)) (p : ℤ) = 0 := by
      change ((p : ℤ) : ZMod p) = 0
      simpa only [Int.cast_natCast] using ZMod.natCast_self p
    simp [hCast, reduce]
  have hPowEqual : (reduce p P) ^ p = (reduce p R) ^ p := by
    simpa only [hEncode] using hEncodedModPrime
  have hReducedP : reduce p P = reduce p R := by
    apply sub_eq_zero.mp
    apply eq_zero_of_pow_eq_zero (n := p)
    rw [sub_pow_char, hPowEqual, sub_self]
  have hTermDvd := prime_power_difference_dvd hp (reduce_eq_iff.mp hReducedP)
  obtain ⟨w, hw⟩ := hTermDvd
  have hCancel : C (p : ℤ) * (firstCorrection n c a P Q - firstCorrection n c a R S) =
      C (p : ℤ) * (C (p : ℤ) * (v - w)) := by
    calc
      C (p : ℤ) * (firstCorrection n c a P Q - firstCorrection n c a R S) =
          encoding n c a P Q - encoding n c a R S - (P ^ p - R ^ p) := by
        simp only [p, encoding]
        ring
      _ = C (p : ℤ) * (C (p : ℤ) * (v - w)) := by rw [hv, hw]; ring
  have hCne : C (p : ℤ) ≠ 0 := by
    have hPos : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp.pos
    exact C_ne_zero.mpr hPos.ne'
  have hCorrDiv : C (p : ℤ) ∣ firstCorrection n c a P Q - firstCorrection n c a R S :=
    ⟨v - w, mul_left_cancel₀ hCne hCancel⟩
  have hCorrEqual := reduce_eq_iff.mpr hCorrDiv
  rw [map_correction, map_correction, ← hReducedP] at hCorrEqual
  have hn : 0 < n := by have := hp.two_le; omega
  have hS' : (reduce p S).natDegree < (reduce p P).natDegree := hReducedP.symm ▸ hS
  exact ⟨hReducedP, firstCorrection_injective hn hc _ hQ hS' hCorrEqual⟩

/-- Any monic outer polynomial with this reduction has the encoding normal form. -/
theorem outer_normal_form {n : ℕ} {O : ℤ[X]} (hDegree : O.natDegree = n + 1) (hMonic : O.Monic)
    (hReduce : reduce (n + 1) O = Polynomial.X ^ (n + 1)) :
    encoding n (O.coeff n / ((n + 1 : ℕ) : ℤ))
      (fun i => O.coeff (n - 1 - i) / ((n + 1 : ℕ) : ℤ)) X 1 = O := by
  let p := n + 1
  let a (i : ℕ) := O.coeff (n - 1 - i) / (p : ℤ)
  have hDiv (j : ℕ) (hj : j < p) : (p : ℤ) ∣ O.coeff j := by
    have hZero := congrArg (fun f : (ZMod p)[X] => f.coeff j) hReduce
    have hj' : j ≠ n + 1 := by exact ne_of_lt hj
    simp only [reduce, coeff_map, coeff_X_pow, ite_eq_right hj'] at hZero
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd (O.coeff j) p).mp hZero
  have hSum (j : ℕ) :
      (∑ i ∈ Finset.range n, a i * (if j = n - 1 - i then 1 else 0)) =
        if j < n then a (n - 1 - j) else 0 := by
    by_cases hj : j < n
    · rw [ite_eq_left hj, Finset.sum_eq_single_of_mem (n - 1 - j) (Finset.mem_range.mpr (by omega))]
      · have hIndex : j = n - 1 - (n - 1 - j) := by omega
        rw [ite_eq_left hIndex, mul_one]
      · intro i hi hne
        have hi' := Finset.mem_range.mp hi
        have hIndex : j ≠ n - 1 - i := by omega
        simp [hIndex]
    · rw [ite_eq_right hj]
      apply Finset.sum_eq_zero
      intro i hi
      have hi' := Finset.mem_range.mp hi
      have hIndex : j ≠ n - 1 - i := by omega
      simp [hIndex]
  ext j
  simp only [encoding, firstCorrection, one_pow, mul_one, coeff_add, coeff_C_mul,
    finsetSum_coeff, coeff_X_pow]
  change (if j = n + 1 then 1 else 0) + (p : ℤ) *
      (O.coeff n / (p : ℤ) * (if j = n then 1 else 0) +
        ∑ i ∈ Finset.range n, a i * (if j = n - 1 - i then 1 else 0)) = O.coeff j
  rw [hSum]
  rcases lt_trichotomy j n with hj | hEqual | hj
  · have hNext : j ≠ n + 1 := by omega
    have hIndex : n - 1 - (n - 1 - j) = j := by omega
    simp only [ite_eq_right hNext, ite_eq_right (ne_of_lt hj), ite_eq_left hj, mul_zero, zero_add, a, hIndex]
    exact Int.mul_ediv_cancel' (hDiv j (by omega))
  · subst j
    simp
    exact Int.mul_ediv_cancel' (hDiv n (by omega))
  · by_cases hTop : j = n + 1
    · subst j
      have hTopCoeff : O.coeff (n + 1) = 1 := by
        rw [← hDegree, coeff_natDegree, hMonic.leadingCoeff]
      simp [hTopCoeff]
    · have hAbove : O.natDegree < j := by omega
      simp [hTop, ne_of_gt hj, not_lt_of_gt hj, coeff_eq_zero_of_natDegree_lt hAbove]

/-- The integral Laplacian characteristic polynomial of the cycle on `p` vertices. -/
noncomputable def cyclePolynomial (p : ℕ) [NeZero p] : ℤ[X] :=
  (2 - shift p ℤ - shift p ℤ ^ (p - 1)).charpoly

/-- Coefficients of the correction below the term linear in the marked polynomial. -/
noncomputable def cycleCorrection (n : ℕ) [NeZero (n + 1)] (i : ℕ) : ℤ :=
  (cyclePolynomial (n + 1)).coeff (n - 1 - i) / ((n + 1 : ℕ) : ℤ)

/-- The homogeneous encoding uses the actual integral cycle polynomial as its outer polynomial. -/
theorem primeCycle_outer_normal_form (n : ℕ) [Fact (n + 1).Prime] [NeZero (n + 1)]
    (hOdd : 2 < n + 1) :
    encoding n (-2) (cycleCorrection n) X 1 = cyclePolynomial (n + 1) := by
  have hDegree : (cyclePolynomial (n + 1)).natDegree = n + 1 := by
    simp [cyclePolynomial, ZMod.card]
  have hMonic : (cyclePolynomial (n + 1)).Monic := Matrix.charpoly_monic _
  have hReduce : reduce (n + 1) (cyclePolynomial (n + 1)) = X ^ (n + 1) :=
    integralPrimeCycle_charpoly_mod_prime (n + 1)
  have hCoeff : (cyclePolynomial (n + 1)).coeff n = -2 * ((n + 1 : ℕ) : ℤ) := by
    simpa only [cyclePolynomial, Nat.add_sub_cancel] using
      integralCycle_second_coefficient (n + 1) hOdd
  have hNonzero : ((n + 1 : ℕ) : ℤ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have hNormalize : (cyclePolynomial (n + 1)).coeff n / ((n + 1 : ℕ) : ℤ) = -2 := by
    rw [hCoeff, mul_comm, Int.mul_ediv_cancel_left _ hNonzero]
  unfold cycleCorrection
  simpa only [hNormalize] using outer_normal_form hDegree hMonic hReduce

/-- The actual odd prime cycle's homogeneous encoding has the modular recovery property. -/
theorem primeCycle_reduction_injective {n : ℕ} [Fact (n + 1).Prime] [NeZero (n + 1)]
    (hOdd : 2 < n + 1) {P Q R S : ℤ[X]}
    (hQ : (reduce (n + 1) Q).natDegree < (reduce (n + 1) P).natDegree)
    (hS : (reduce (n + 1) S).natDegree < (reduce (n + 1) R).natDegree)
    (hEqual : reduce ((n + 1)^2) (encoding n (-2) (cycleCorrection n) P Q) =
      reduce ((n + 1)^2) (encoding n (-2) (cycleCorrection n) R S)) :
    reduce (n + 1) P = reduce (n + 1) R ∧ reduce (n + 1) Q = reduce (n + 1) S := by
  have hNonzero : ((-2 : ℤ) : ZMod (n + 1)) ≠ 0 := by
    intro hZero
    have hDvd := (ZMod.intCast_zmod_eq_zero_iff_dvd (-2) (n + 1)).mp hZero
    have hDvdPos : ((n + 1 : ℕ) : ℤ) ∣ 2 := by simpa using hDvd
    have hNat : n + 1 ∣ 2 := by exact_mod_cast hDvdPos
    exact (not_le_of_gt hOdd) (Nat.le_of_dvd (by decide) hNat)
  exact reduction_injective (Fact.out : (n + 1).Prime) hNonzero (cycleCorrection n) hQ hS hEqual

end PentagonPrimeFullRecovery
