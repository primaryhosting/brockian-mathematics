module
public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Multiplicity decoding for the pentagon rooted-product polynomial

The three monic factors are the dark factor, the unperturbed active factor,
and the product of the two perturbed active factors.
-/

noncomputable section

open Polynomial

namespace RiemannLab.PentagonMultiplicity

variable {K : Type*} [Field K]

private theorem multiplicity_pow (x : K) (f : K[X]) (hf : f ≠ 0) (n : ℕ) :
    rootMultiplicity x (f ^ n) = n * rootMultiplicity x f := by
  induction n with
  | zero =>
      simp [rootMultiplicity_eq_zero]
  | succ n ih =>
      rw [pow_succ, rootMultiplicity_mul (mul_ne_zero (pow_ne_zero n hf) hf), ih,
        Nat.succ_mul]

/-- At any root, division by five recovers the dark factor and the two binary
places of the remainder recover the two square-free factors. This allows all
three factors to have roots in common. -/
theorem decode_multiplicities (D p B : K[X]) (x : K)
    (hD : D ≠ 0) (hp : p ≠ 0) (hB : B ≠ 0)
    (hs₁ : rootMultiplicity x p ≤ 1) (hs₂ : rootMultiplicity x B ≤ 1) :
    let m := rootMultiplicity x (D ^ 5 * p * B ^ 2)
    m / 5 = rootMultiplicity x D ∧
      m % 5 % 2 = rootMultiplicity x p ∧
      m % 5 / 2 = rootMultiplicity x B := by
  dsimp only
  rw [rootMultiplicity_mul (mul_ne_zero (mul_ne_zero (pow_ne_zero 5 hD) hp)
    (pow_ne_zero 2 hB)), rootMultiplicity_mul (mul_ne_zero (pow_ne_zero 5 hD) hp),
    multiplicity_pow x D hD, multiplicity_pow x B hB]
  have hmod : (5 * rootMultiplicity x D + rootMultiplicity x p +
      2 * rootMultiplicity x B) % 5 = rootMultiplicity x p + 2 * rootMultiplicity x B := by
    omega
  rw [hmod]
  omega

private theorem eq_of_monic_splits_multiplicities (A B : K[X]) (hA : A.Monic)
    (hB : B.Monic) (sA : A.Splits) (sB : B.Splits)
    (he : ∀ x, rootMultiplicity x A = rootMultiplicity x B) : A = B := by
  classical
  have hr : A.roots = B.roots := by
    apply Multiset.ext.mpr
    intro x
    simp only [Polynomial.count_roots]
    exact he x
  rw [sA.eq_prod_roots_of_monic hA, sB.eq_prod_roots_of_monic hB, hr]

/-- The product determines all three factors under the splitting and multiplicity
bounds that follow from the real rank-one spectral argument. -/
theorem split_factors_unique (D₁ p₁ B₁ D₂ p₂ B₂ : K[X])
    (hD₁ : D₁.Monic) (hp₁ : p₁.Monic) (hB₁ : B₁.Monic)
    (hD₂ : D₂.Monic) (hp₂ : p₂.Monic) (hB₂ : B₂.Monic)
    (sD₁ : D₁.Splits) (sp₁ : p₁.Splits) (sB₁ : B₁.Splits)
    (sD₂ : D₂.Splits) (sp₂ : p₂.Splits) (sB₂ : B₂.Splits)
    (hs₁ : ∀ x, rootMultiplicity x p₁ ≤ 1 ∧ rootMultiplicity x B₁ ≤ 1)
    (hs₂ : ∀ x, rootMultiplicity x p₂ ≤ 1 ∧ rootMultiplicity x B₂ ≤ 1)
    (hF : D₁ ^ 5 * p₁ * B₁ ^ 2 = D₂ ^ 5 * p₂ * B₂ ^ 2) :
    D₁ = D₂ ∧ p₁ = p₂ ∧ B₁ = B₂ := by
  have h x : rootMultiplicity x D₁ = rootMultiplicity x D₂ ∧
      rootMultiplicity x p₁ = rootMultiplicity x p₂ ∧
      rootMultiplicity x B₁ = rootMultiplicity x B₂ := by
    obtain ⟨a, b, c⟩ := decode_multiplicities D₁ p₁ B₁ x hD₁.ne_zero hp₁.ne_zero
      hB₁.ne_zero (hs₁ x).1 (hs₁ x).2
    obtain ⟨d, e, f⟩ := decode_multiplicities D₂ p₂ B₂ x hD₂.ne_zero hp₂.ne_zero
      hB₂.ne_zero (hs₂ x).1 (hs₂ x).2
    exact ⟨a.symm.trans (hF ▸ d), b.symm.trans (hF ▸ e), c.symm.trans (hF ▸ f)⟩
  exact ⟨eq_of_monic_splits_multiplicities _ _ hD₁ hD₂ sD₁ sD₂ fun x => (h x).1,
    eq_of_monic_splits_multiplicities _ _ hp₁ hp₂ sp₁ sp₂ fun x => (h x).2.1,
    eq_of_monic_splits_multiplicities _ _ hB₁ hB₂ sB₁ sB₂ fun x => (h x).2.2⟩

/-- After recovering the unperturbed and paired factors, the root-minor
factor is unique among polynomials of smaller degree. -/
theorem root_minor_factor_unique [CharZero K] (p q₁ q₂ : K[X])
    (h₁ : q₁.natDegree < p.natDegree) (h₂ : q₂.natDegree < p.natDegree)
    (h : p ^ 2 - 5 * p * q₁ + 5 * q₁ ^ 2 = p ^ 2 - 5 * p * q₂ + 5 * q₂ ^ 2) :
    q₁ = q₂ := by
  have hz : (5 : K[X]) * ((q₁ - q₂) * (q₁ + q₂ - p)) = 0 := by
    linear_combination h
  have hn : q₁ + q₂ - p ≠ 0 := by
    intro hh
    have hdeg := (Polynomial.natDegree_add_le q₁ q₂).trans_lt (max_lt h₁ h₂)
    rw [sub_eq_zero.mp hh] at hdeg
    exact lt_irrefl _ hdeg
  have hh := (mul_eq_zero.mp hz).resolve_left (by norm_num)
  exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_right hn)

/-- The factor carrying the two rank-one perturbations on the pentagon. -/
def pairedFactor (p q : K[X]) : K[X] := p ^ 2 - 5 * p * q + 5 * q ^ 2

/-- The unperturbed multiplicity is readable directly from the product count if
the three blocks share a dark multiplicity and at most one sees the root. -/
theorem unperturbed_count (d a b c : ℕ) (habc : a + b + c ≤ 1) :
    let m := (d + a) + 2 * (d + b) + 2 * (d + c)
    m / 5 + m % 5 % 2 = d + a := by
  dsimp only
  have hd : ((d + a) + 2 * (d + b) + 2 * (d + c)) / 5 = d := by omega
  have hr : ((d + a) + 2 * (d + b) + 2 * (d + c)) % 5 = a + 2 * b + 2 * c := by
    omega
  rw [hd, hr]
  omega

/-- If the unperturbed characteristic polynomial is known, equality of product
polynomials determines the root minor without any simple-root hypotheses. -/
theorem root_minor_eq_of_same_attachment_polynomial [CharZero K]
    (P Q₁ Q₂ : K[X]) (hP : P.Monic)
    (hm₁ : (pairedFactor P Q₁).Monic) (hm₂ : (pairedFactor P Q₂).Monic)
    (hdeg₁ : Q₁.natDegree < P.natDegree) (hdeg₂ : Q₂.natDegree < P.natDegree)
    (h : P * pairedFactor P Q₁ ^ 2 = P * pairedFactor P Q₂ ^ 2) : Q₁ = Q₂ := by
  have hs := mul_left_cancel₀ hP.ne_zero h
  have hfact : (pairedFactor P Q₁ - pairedFactor P Q₂) *
      (pairedFactor P Q₁ + pairedFactor P Q₂) = 0 := by linear_combination hs
  have hne : pairedFactor P Q₁ + pairedFactor P Q₂ ≠ 0 := by
    intro hh
    have hcoeff := congrArg leadingCoeff (eq_neg_of_add_eq_zero_left hh)
    rw [hm₁.leadingCoeff, leadingCoeff_neg, hm₂.leadingCoeff] at hcoeff
    norm_num at hcoeff
  exact root_minor_factor_unique _ _ _ hdeg₁ hdeg₂
    (sub_eq_zero.mp ((mul_eq_zero.mp hfact).resolve_right hne))

/-- Extract a common factor from the attachment and root-minor polynomials. -/
theorem rooted_factorization (D p q : K[X]) :
    (D * p) * ((D * p) ^ 2 - 5 * (D * p) * (D * q) + 5 * (D * q) ^ 2) ^ 2 =
      D ^ 5 * p * pairedFactor p q ^ 2 := by
  unfold pairedFactor
  ring

/-- Exact recovery of the attachment and root-minor polynomials when the split
factors satisfy the simple-root bounds. -/
theorem exact_rooted_data_unique_of_split [CharZero K]
    (D₁ p₁ q₁ D₂ p₂ q₂ : K[X])
    (hD₁ : D₁.Monic) (hp₁ : p₁.Monic) (hB₁ : (pairedFactor p₁ q₁).Monic)
    (hD₂ : D₂.Monic) (hp₂ : p₂.Monic) (hB₂ : (pairedFactor p₂ q₂).Monic)
    (sD₁ : D₁.Splits) (sp₁ : p₁.Splits) (sB₁ : (pairedFactor p₁ q₁).Splits)
    (sD₂ : D₂.Splits) (sp₂ : p₂.Splits) (sB₂ : (pairedFactor p₂ q₂).Splits)
    (hs₁ : ∀ x, rootMultiplicity x p₁ ≤ 1 ∧ rootMultiplicity x (pairedFactor p₁ q₁) ≤ 1)
    (hs₂ : ∀ x, rootMultiplicity x p₂ ≤ 1 ∧ rootMultiplicity x (pairedFactor p₂ q₂) ≤ 1)
    (hd₁ : q₁.natDegree < p₁.natDegree) (hd₂ : q₂.natDegree < p₂.natDegree)
    (hF : D₁ ^ 5 * p₁ * pairedFactor p₁ q₁ ^ 2 = D₂ ^ 5 * p₂ * pairedFactor p₂ q₂ ^ 2) :
    D₁ * p₁ = D₂ * p₂ ∧ D₁ * q₁ = D₂ * q₂ := by
  obtain ⟨rfl, rfl, hB⟩ := split_factors_unique _ _ _ _ _ _
    hD₁ hp₁ hB₁ hD₂ hp₂ hB₂ sD₁ sp₁ sB₁ sD₂ sp₂ sB₂ hs₁ hs₂ hF
  have hq := root_minor_factor_unique _ _ _ hd₁ hd₂ hB
  exact ⟨rfl, congrArg (D₁ * ·) hq⟩

end RiemannLab.PentagonMultiplicity
