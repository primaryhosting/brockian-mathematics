module
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The first modular correction determines the marked polynomial

For a prime cycle with `n + 1` vertices, the first correction is homogeneous
in `P` and `Q`. Its term linear in `Q` has a nonzero coefficient. The result
below proves injectivity of that correction for fixed `P` over any integral
domain, provided `Q` has strictly smaller degree than `P`.
-/

open Polynomial
open scoped BigOperators

namespace PentagonPrimeModularRecovery

variable {K : Type*} [CommRing K] [IsDomain K]

/-- Separate the term linear in `q` from the higher powers of `q`. -/
noncomputable def firstCorrection (n : ℕ) (c : K) (coeff : ℕ → K) (p q : K[X]) : K[X] :=
  C c * p ^ n * q +
    ∑ i ∈ Finset.range n, C (coeff i) * p ^ (n - 1 - i) * q ^ (i + 2)

private noncomputable def powerDifferenceQuotient (q r : K[X]) (k : ℕ) : K[X] :=
  ∑ j ∈ Finset.range k, q ^ j * r ^ (k - 1 - j)

private theorem natDegree_powerDifferenceQuotient_le {q r : K[X]} {M : ℕ} (k : ℕ)
    (hq : q.natDegree ≤ M) (hr : r.natDegree ≤ M) :
    (powerDifferenceQuotient q r k).natDegree ≤ (k - 1) * M := by
  unfold powerDifferenceQuotient
  apply natDegree_sum_le_of_forall_le
  intro j hj
  have hIndex : j < k := Finset.mem_range.mp hj
  calc
    (q ^ j * r ^ (k - 1 - j)).natDegree ≤
        j * q.natDegree + (k - 1 - j) * r.natDegree := by
      simpa only [natDegree_pow] using natDegree_mul_le (p := q ^ j) (q := r ^ (k - 1 - j))
    _ ≤ j * M + (k - 1 - j) * M := by
      exact Nat.add_le_add (Nat.mul_le_mul_left _ hq) (Nat.mul_le_mul_left _ hr)
    _ = (k - 1) * M := by
      rw [← Nat.add_mul]
      have hExponents : j + (k - 1 - j) = k - 1 := by omega
      rw [hExponents]

/-- The correction uniquely determines `q` among polynomials of degree below `p`. -/
theorem firstCorrection_injective {n : ℕ} (hn : 0 < n) {c : K} (hc : c ≠ 0)
    (coeff : ℕ → K) {p q r : K[X]} (hq : q.natDegree < p.natDegree)
    (hr : r.natDegree < p.natDegree)
    (hEqual : firstCorrection n c coeff p q = firstCorrection n c coeff p r) : q = r := by
  let term (i : ℕ) : K[X] :=
    C (coeff i) * p ^ (n - 1 - i) * powerDifferenceQuotient q r (i + 2)
  let tail : K[X] := ∑ i ∈ Finset.range n, term i
  let M := max q.natDegree r.natDegree
  have hM : M < p.natDegree := max_lt_iff.mpr ⟨hq, hr⟩
  have hp : 0 < p.natDegree := Nat.zero_lt_of_lt hq
  have hTarget : 0 < n * p.natDegree := Nat.mul_pos hn hp

  have hTerm (i : ℕ) (hi : i ∈ Finset.range n) :
      (term i).natDegree < n * p.natDegree := by
    have hi' : i < n := Finset.mem_range.mp hi
    have hqM : q.natDegree ≤ M := le_max_left _ _
    have hrM : r.natDegree ≤ M := le_max_right _ _
    have hPower : (powerDifferenceQuotient q r (i + 2)).natDegree ≤ (i + 1) * M := by
      simpa using natDegree_powerDifferenceQuotient_le (i + 2) hqM hrM
    calc
      (term i).natDegree ≤ (n - 1 - i) * p.natDegree + (i + 1) * M := by
        unfold term
        refine natDegree_mul_le.trans (Nat.add_le_add ?_ hPower)
        simpa only [natDegree_C, natDegree_pow, zero_add] using
          natDegree_mul_le (p := C (coeff i)) (q := p ^ (n - 1 - i))
      _ < (n - 1 - i) * p.natDegree + (i + 1) * p.natDegree :=
        Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left hM (Nat.zero_lt_succ i)) _
      _ = n * p.natDegree := by
        rw [← Nat.add_mul]
        have hExponents : (n - 1 - i) + (i + 1) = n := by omega
        rw [hExponents]

  have hTail : tail.natDegree < n * p.natDegree := by
    have hBound : tail.natDegree ≤ n * p.natDegree - 1 := by
      unfold tail
      apply natDegree_sum_le_of_forall_le
      intro i hi
      have h := hTerm i hi
      omega
    omega

  have hLead : (C c * p ^ n).natDegree = n * p.natDegree := by
    rw [natDegree_C_mul hc, natDegree_pow]
  have hFactor : C c * p ^ n + tail ≠ 0 := by
    have hCompare : tail.natDegree < (C c * p ^ n).natDegree := hLead.symm ▸ hTail
    have hDegree := natDegree_add_eq_left_of_natDegree_lt hCompare
    intro hZero
    rw [hZero, natDegree_zero, hLead] at hDegree
    omega

  have hDifference :
      firstCorrection n c coeff p q - firstCorrection n c coeff p r =
        (C c * p ^ n + tail) * (q - r) := by
    calc
      firstCorrection n c coeff p q - firstCorrection n c coeff p r =
          C c * p ^ n * (q - r) +
            ∑ i ∈ Finset.range n, C (coeff i) * p ^ (n - 1 - i) *
              (q ^ (i + 2) - r ^ (i + 2)) := by
        unfold firstCorrection
        simp only [mul_sub, Finset.sum_sub_distrib]
        ring
      _ = C c * p ^ n * (q - r) + ∑ i ∈ Finset.range n, term i * (q - r) := by
        apply congrArg (fun z : K[X] => C c * p ^ n * (q - r) + z)
        apply Finset.sum_congr rfl
        intro i _
        unfold term
        have hPower : powerDifferenceQuotient q r (i + 2) * (q - r) =
            q ^ (i + 2) - r ^ (i + 2) := geom_sum₂_mul q r (i + 2)
        rw [← hPower]
        simp only [mul_assoc]
      _ = (C c * p ^ n + tail) * (q - r) := by
        unfold tail
        rw [add_mul, Finset.sum_mul]

  have hZero : (C c * p ^ n + tail) * (q - r) = 0 := by
    rw [← hDifference, hEqual, sub_self]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hZero).resolve_left hFactor)

end PentagonPrimeModularRecovery
