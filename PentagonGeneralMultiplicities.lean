module
public import PentagonCyclicBlocks
public import PentagonCyclicFactors
public import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section

/-!
# Multiplicity residues without a cyclicity assumption

For a real symmetric attachment and any marked vector, each eigenspace of a
rank-one update has a common invisible subspace plus at most one visible
direction. At a given eigenvalue, only one update parameter has a visible
contribution, even if the eigenvalue coincides with an invisible mode.
-/
namespace Brockian.PentagonGeneralMultiplicities

open Matrix Polynomial Module
open Brockian.PentagonCyclicBlocks (update)

noncomputable section

variable {m : Type*} [Fintype m] [DecidableEq m]

abbrev E (A : Matrix m m ℝ) (a : ℝ) : Submodule ℝ (EuclideanSpace ℝ m) :=
  Module.End.eigenspace (Matrix.toEuclideanLin A) a

private theorem eigenspace_iff {A : Matrix m m ℝ} {a : ℝ} {v : EuclideanSpace ℝ m} :
    v ∈ E A a ↔ A *ᵥ (⇑v) = a • (⇑v) := by
  rw [E, Module.End.mem_eigenspace_iff]
  exact (WithLp.ofLp_injective 2).eq_iff.symm

def observe (e : m → ℝ) : EuclideanSpace ℝ m →ₗ[ℝ] ℝ where
  toFun v := e ⬝ᵥ ⇑v
  map_add' x y := dotProduct_add e (⇑x) (⇑y)
  map_smul' c x := dotProduct_smul c e (⇑x)

/-- The eigenspace directions of the base matrix that vanish under the observation. -/
def invisible (A : Matrix m m ℝ) (e : m → ℝ) (a : ℝ) : Submodule ℝ (EuclideanSpace ℝ m) :=
  E A a ⊓ (observe e).ker

def observedEigenspace (A : Matrix m m ℝ) (e : m → ℝ) (μ a : ℝ) :
    E (update A e μ) a →ₗ[ℝ] ℝ := (observe e).comp (E (update A e μ) a).subtype

/-- At least one vector in the eigenspace is detected by the marked vector. -/
def Visible (A : Matrix m m ℝ) (e : m → ℝ) (μ a : ℝ) : Prop :=
  ∃ v : E (update A e μ) a, observedEigenspace A e μ a v ≠ 0

/-- The contribution of a visible direction to an eigenvalue multiplicity. -/
def visibleMultiplicity (A : Matrix m m ℝ) (e : m → ℝ) (μ a : ℝ) : ℕ := by
  classical exact if Visible A e μ a then 1 else 0

omit [DecidableEq m] in
private theorem update_mulVec (A : Matrix m m ℝ) (e v : m → ℝ) (μ : ℝ) :
    update A e μ *ᵥ v = A *ᵥ v + (μ * (e ⬝ᵥ v)) • e := by
  rw [PentagonCyclicBlocks.update, Matrix.add_mulVec, Matrix.smul_mulVec,
    Matrix.vecMulVec_mulVec]
  ext i
  simp [mul_assoc]

private theorem kernel_map_eq (A : Matrix m m ℝ) (e : m → ℝ) (μ a : ℝ) :
    (observedEigenspace A e μ a).ker.map (E (update A e μ) a).subtype = invisible A e a := by
  ext x
  constructor
  · rintro ⟨v, hv, rfl⟩
    have hz : e ⬝ᵥ ⇑(v : EuclideanSpace ℝ m) = 0 := LinearMap.mem_ker.mp hv
    have he := eigenspace_iff.mp v.property
    exact ⟨eigenspace_iff.mpr (by simpa [update_mulVec, hz] using he),
      LinearMap.mem_ker.mpr hz⟩
  · intro hx
    have hz : e ⬝ᵥ ⇑x = 0 := LinearMap.mem_ker.mp hx.2
    have hbase := eigenspace_iff.mp hx.1
    have hnew : x ∈ E (update A e μ) a := eigenspace_iff.mpr (by simp [update_mulVec, hz, hbase])
    exact ⟨⟨x, hnew⟩, LinearMap.mem_ker.mpr hz, rfl⟩

private theorem dim_observed (A : Matrix m m ℝ) (e : m → ℝ) (μ a : ℝ) :
    finrank ℝ (observedEigenspace A e μ a).range = visibleMultiplicity A e μ a := by
  classical
  unfold visibleMultiplicity
  by_cases h : Visible A e μ a
  · obtain ⟨v, hv⟩ := h
    have hnz : observedEigenspace A e μ a ≠ 0 := by
      intro heq
      exact hv (by rw [heq]; rfl)
    rw [Module.Dual.range_eq_top_of_ne_zero hnz, finrank_top, CommSemiring.finrank_self, ite_eq_left]
    exact ⟨v, hv⟩
  · have hz : observedEigenspace A e μ a = 0 := by
      ext v
      by_contra hv
      exact h ⟨v, hv⟩
    rw [hz, LinearMap.range_zero, finrank_bot, ite_eq_right h]

/-- The dimension of each updated eigenspace is the common invisible dimension plus zero or one. -/
theorem eigenspace_finrank_update (A : Matrix m m ℝ) (e : m → ℝ) (μ a : ℝ) :
    finrank ℝ (E (update A e μ) a) =
      finrank ℝ (invisible A e a) + visibleMultiplicity A e μ a := by
  have hker : finrank ℝ (observedEigenspace A e μ a).ker = finrank ℝ (invisible A e a) := by
    rw [← kernel_map_eq, Submodule.finrank_map_subtype_eq]
  rw [← (observedEigenspace A e μ a).finrank_range_add_finrank_ker, dim_observed, hker, add_comm]

/-- A fixed eigenvalue can have a visible direction for at most one update parameter. -/
theorem visible_parameter_eq {A : Matrix m m ℝ} {e : m → ℝ} {μ ν a : ℝ}
    (hs : A.IsSymm) (hu : Visible A e μ a) (hv : Visible A e ν a) : μ = ν := by
  obtain ⟨u, hu⟩ := hu
  obtain ⟨v, hv⟩ := hv
  let x : m → ℝ := ⇑(u : EuclideanSpace ℝ m)
  let y : m → ℝ := ⇑(v : EuclideanSpace ℝ m)
  have hu' : update A e μ *ᵥ x = a • x := eigenspace_iff.mp u.property
  have hv' : update A e ν *ᵥ y = a • y := eigenspace_iff.mp v.property
  have hx : e ⬝ᵥ x ≠ 0 := hu
  have hy : e ⬝ᵥ y ≠ 0 := hv
  have hu'' := congrArg (fun w => y ⬝ᵥ w) hu'
  have hv'' := congrArg (fun w => x ⬝ᵥ w) hv'
  simp only [update_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul] at hu'' hv''
  rw [← hs.eq, Matrix.dotProduct_transpose_mulVec] at hu''
  rw [dotProduct_comm y x, dotProduct_comm y e] at hu''
  rw [dotProduct_comm x e] at hv''
  have hh : (μ - ν) * (e ⬝ᵥ x) * (e ⬝ᵥ y) = 0 := by
    linear_combination hu'' - hv''
  exact sub_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp hh).resolve_right hy)).resolve_right hx)

omit [Fintype m] [DecidableEq m] in
private theorem symm_update {A : Matrix m m ℝ} (hA : A.IsSymm) (e : m → ℝ) (μ : ℝ) :
    (update A e μ).IsSymm := by
  apply Matrix.IsSymm.ext
  intro i j
  simp only [PentagonCyclicBlocks.update, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.vecMulVec_apply]
  rw [hA.apply i j, mul_comm (e j) (e i)]

private theorem rootMultiplicity_eq_finrank (A : Matrix m m ℝ) (hA : A.IsHermitian) (a : ℝ) :
    A.charpoly.rootMultiplicity a = finrank ℝ (E A a) := by
  classical
  rw [← Polynomial.count_roots, hA.roots_charpoly_eq_eigenvalues]
  change (Multiset.map hA.eigenvalues Finset.univ.val).count a = _
  rw [Multiset.count_eq_card_filter_eq, Multiset.filter_map, Multiset.card_map]
  change ((Finset.univ.filter fun i => a = hA.eigenvalues i).card) =
    finrank ℝ (Module.End.eigenspace (Matrix.toEuclideanLin A) a)
  let hs := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
  have hd := hs.card_filter_eigenvalues_eq finrank_euclideanSpace a
  rw [← hd]
  apply Finset.card_equiv (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card m))).symm
  intro i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨Eq.symm, Eq.symm⟩

/-- The dimension decomposition gives the actual algebraic root multiplicity. -/
theorem rootMultiplicity_update {A : Matrix m m ℝ} (hs : A.IsSymm)
    (e : m → ℝ) (μ a : ℝ) :
    (update A e μ).charpoly.rootMultiplicity a =
      finrank ℝ (invisible A e a) + visibleMultiplicity A e μ a := by
  rw [rootMultiplicity_eq_finrank _ (Matrix.isHermitian_iff_isSymm.mpr (symm_update hs e μ)),
    eigenspace_finrank_update]

open Brockian.PentagonCyclicFactors (mark low high low_pos high_pos low_ne_high pairedFactor
  paired_as_charpolys paired_factor_monic)
open Brockian.PentagonRootedProductMatrix (rootedProduct pentagonLaplacian charpoly_rootedPentagon)

/-- For any real symmetric attachment and any root, the actual product has the
    fivefold invisible multiplicity and at most one responding block at each root. -/
theorem pentagon_multiplicity_components {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (hs : A.IsSymm) (r : Fin (n + 1)) (x : ℝ) :
    ∃ d a b c : ℕ, a + b + c ≤ 1 ∧
      A.charpoly.rootMultiplicity x = d + a ∧
      (rootedProduct A pentagonLaplacian r).charpoly.rootMultiplicity x =
        (d + a) + 2 * (d + b) + 2 * (d + c) := by
  classical
  let d := finrank ℝ (invisible A (mark r) x)
  let a := visibleMultiplicity A (mark r) 0 x
  let b := visibleMultiplicity A (mark r) low x
  let c := visibleMultiplicity A (mark r) high x
  let Q := (A.submatrix r.succAbove r.succAbove).charpoly
  have h01 : ¬(Visible A (mark r) 0 x ∧ Visible A (mark r) low x) := by
    rintro ⟨h₀, h₁⟩
    exact (ne_of_lt low_pos) (visible_parameter_eq hs h₀ h₁)
  have h02 : ¬(Visible A (mark r) 0 x ∧ Visible A (mark r) high x) := by
    rintro ⟨h₀, h₂⟩
    exact (ne_of_lt high_pos) (visible_parameter_eq hs h₀ h₂)
  have h12 : ¬(Visible A (mark r) low x ∧ Visible A (mark r) high x) := by
    rintro ⟨h₁, h₂⟩
    exact low_ne_high (visible_parameter_eq hs h₁ h₂)
  have habc : a + b + c ≤ 1 := by
    by_cases h₀ : Visible A (mark r) 0 x <;> by_cases h₁ : Visible A (mark r) low x <;>
      by_cases h₂ : Visible A (mark r) high x <;>
      simp only [a, b, c, visibleMultiplicity, h₀, h₁, h₂, ite_true, ite_false]
    all_goals
      first
      | omega
      | exact False.elim (h01 ⟨h₀, h₁⟩)
      | exact False.elim (h02 ⟨h₀, h₂⟩)
      | exact False.elim (h12 ⟨h₁, h₂⟩)
  have hP : A.charpoly.rootMultiplicity x = d + a := by
    simpa [PentagonCyclicBlocks.update, a, d] using rootMultiplicity_update hs (mark r) 0 x
  have hB : (pairedFactor A.charpoly Q).rootMultiplicity x = (d + b) + (d + c) := by
    change (pairedFactor A.charpoly (A.submatrix r.succAbove r.succAbove).charpoly).rootMultiplicity x = _
    rw [paired_as_charpolys, Polynomial.rootMultiplicity_mul
      (mul_ne_zero (Matrix.charpoly_monic _).ne_zero (Matrix.charpoly_monic _).ne_zero),
      rootMultiplicity_update hs (mark r) low x, rootMultiplicity_update hs (mark r) high x]
  have hB0 : pairedFactor A.charpoly Q ≠ 0 := (paired_factor_monic A r).ne_zero
  refine ⟨d, a, b, c, habc, hP, ?_⟩
  rw [charpoly_rootedPentagon]
  change (A.charpoly * pairedFactor A.charpoly Q ^ 2).rootMultiplicity x = _
  rw [Polynomial.rootMultiplicity_mul (mul_ne_zero A.charpoly_monic.ne_zero (pow_ne_zero _ hB0)),
    pow_two, Polynomial.rootMultiplicity_mul (mul_ne_zero hB0 hB0), hP, hB]
  omega

/-- Recover the unshifted attachment's multiplicity from the actual product. -/
theorem recover_unshifted_multiplicity {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (hs : A.IsSymm) (r : Fin (n + 1)) (x : ℝ) :
    let m := (rootedProduct A pentagonLaplacian r).charpoly.rootMultiplicity x
    m / 5 + m % 5 % 2 = A.charpoly.rootMultiplicity x := by
  dsimp only
  obtain ⟨d, a, b, c, habc, hP, hF⟩ := pentagon_multiplicity_components A hs r x
  rw [hP, hF]
  have hd : ((d + a) + 2 * (d + b) + 2 * (d + c)) / 5 = d := by omega
  have hr : ((d + a) + 2 * (d + b) + 2 * (d + c)) % 5 = a + 2 * b + 2 * c := by omega
  rw [hd, hr]
  omega

#print axioms rootMultiplicity_update
#print axioms visible_parameter_eq
#print axioms pentagon_multiplicity_components
#print axioms recover_unshifted_multiplicity

end

end Brockian.PentagonGeneralMultiplicities
