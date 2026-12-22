import Brockian.RiemannXiFunctionalEquation

/-!
# The zero-indexed diagonal operator and the Brockian criterion

This research module establishes a conditional construction and an equivalence.
The input includes the zero set. No proof of RH is supplied. The operator
exists without RH, whereas its symmetry is equivalent to RH.
See the companion notes for scope, replay and the role of the ξ endpoints.
-/

namespace Brockian.RiemannScaffold

open Complex

/-- **The nontrivial zeros of `ζ`**, as a type: the complex numbers satisfying exactly the
three conditions that appear in `BrockianSystem.eigen_of_zero` and in Mathlib's
`RiemannHypothesis` (a zero, not on the trivial-zero lattice `-2(n+1)`, and not `1`). -/
def NontrivialZero : Type :=
  {s : ℂ // riemannZeta s = 0 ∧ (¬ ∃ n : ℕ, s = -2 * ((n : ℂ) + 1)) ∧ s ≠ 1}

/-! ## Maximal multiplication on square-summable complex families

There is no boundedness assumption on the multiplier. Its domain is exactly
the set on which multiplication preserves square summability. -/

namespace Diagonal

variable {ι : Type}

noncomputable abbrev Space (ι : Type) := lp (fun _ : ι => ℂ) 2

noncomputable def domain (m : ι → ℂ) : Submodule ℂ (Space ι) where
  carrier := {f | Memℓp (fun i => m i * f i) 2}
  zero_mem' := by
    change Memℓp (fun i => m i * (0 : Space ι) i) 2
    simp only [lp.coeFn_zero, Pi.zero_apply, mul_zero]
    exact (zero_memℓp : Memℓp (0 : ι → ℂ) 2)
  add_mem' := by
    intro f g hf hg
    change Memℓp (fun i => m i * f i) 2 at hf
    change Memℓp (fun i => m i * g i) 2 at hg
    change Memℓp (fun i => m i * (f+g) i) 2
    simp only [lp.coeFn_add, Pi.add_apply, mul_add]
    exact hf.add hg
  smul_mem' := by
    intro a f hf
    change Memℓp (fun i => m i * f i) 2 at hf
    change Memℓp (fun i => m i * (a • f) i) 2
    simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, mul_left_comm (m _) a]
    exact hf.const_smul a

noncomputable def op (m : ι → ℂ) : Space ι →ₗ.[ℂ] Space ι where
  domain := domain m
  toFun :=
    { toFun := fun x => ⟨fun i => m i * (x : Space ι) i, x.property⟩
      map_add' := by
        intro x y
        apply lp.ext
        funext i
        change m i * ((x : Space ι) i + (y : Space ι) i) =
          m i * (x : Space ι) i + m i * (y : Space ι) i
        exact mul_add _ _ _
      map_smul' := by
        intro a x
        apply lp.ext
        funext i
        change m i * (a * (x : Space ι) i) = a * (m i * (x : Space ι) i)
        exact mul_left_comm _ _ _ }

theorem op_apply (m : ι → ℂ) (x : (op m).domain) (i : ι) :
    (op m x : Space ι) i = m i * (x : Space ι) i := rfl

theorem mem_domain (m : ι → ℂ) (x : Space ι) :
    x ∈ (op m).domain ↔ Memℓp (fun i => m i * x i) 2 := Iff.rfl

theorem single_mem (m : ι → ℂ) (i : ι) (a : ℂ) [DecidableEq ι] :
    (lp.single 2 i a : Space ι) ∈ (op m).domain := by
  rw [mem_domain]
  have h : (fun j => m j * (lp.single 2 i a : Space ι) j) =
      ⇑(lp.single 2 i (m i * a) : Space ι) := by
    funext j
    by_cases he : j = i
    · subst j
      rw [lp.single_apply_self, lp.single_apply_self]
    · rw [lp.single_apply_ne _ _ _ he, lp.single_apply_ne _ _ _ he, mul_zero]
  rw [h]
  exact (lp.single 2 i (m i*a) : Space ι).property

theorem dense (m : ι → ℂ) : Dense ((op m).domain : Set (Space ι)) := by
  classical
  intro f
  apply mem_closure_of_tendsto (lp.hasSum_single (by norm_num) f)
  exact Filter.Eventually.of_forall (fun s =>
    (op m).domain.sum_mem fun i _ => single_mem m i (f i))

noncomputable def basis (m : ι → ℂ) (i : ι) [DecidableEq ι] : (op m).domain :=
  ⟨lp.single 2 i (1 : ℂ), single_mem m i 1⟩

theorem basis_ne (m : ι → ℂ) (i : ι) [DecidableEq ι] :
    (basis m i : Space ι) ≠ 0 := by
  intro h
  have h' := congrArg (fun x : Space ι => x i) h
  change (lp.single 2 i (1 : ℂ) : Space ι) i = 0 at h'
  rw [lp.single_apply_self] at h'
  exact one_ne_zero h'

theorem op_basis (m : ι → ℂ) (i : ι) [DecidableEq ι] :
    (op m (basis m i) : Space ι) = m i • (basis m i : Space ι) := by
  apply lp.ext
  funext j
  rw [op_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  by_cases he : j = i
  · subst j
    rfl
  · change m j * (lp.single 2 i (1 : ℂ) : Space ι) j =
        m i * (lp.single 2 i (1 : ℂ) : Space ι) j
    rw [lp.single_apply_ne _ _ _ he, mul_zero, mul_zero]

theorem formal_conj (m : ι → ℂ) :
    (op m).IsFormalAdjoint (op (fun i => (starRingEnd ℂ) (m i))) := by
  intro x y
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  apply tsum_congr
  intro i
  rw [op_apply, op_apply]
  change inner ℂ (m i • (x : Space ι) i) ((y : Space ι) i) =
    inner ℂ ((x : Space ι) i) ((starRingEnd ℂ) (m i) • (y : Space ι) i)
  rw [inner_smul_left, inner_smul_right]

theorem symmetric_iff (m : ι → ℂ) :
    (op m).IsFormalAdjoint (op m) ↔ ∀ i, (m i).im = 0 := by
  classical
  constructor
  · exact fun h i => symmetric_eigenvalue_im_zero h (basis_ne m i) (op_basis m i)
  · intro h
    have he : (fun i => (starRingEnd ℂ) (m i)) = m :=
      funext (fun i => Complex.conj_eq_iff_im.mpr (h i))
    have hsym := formal_conj m
    rw [he] at hsym
    exact hsym

/-- Testing a vector in the adjoint domain against a single coordinate
determines that coordinate of its image. -/
theorem adjoint_apply (m : ι → ℂ) (x : (op m).adjoint.domain) (i : ι) :
    ((op m).adjoint x : Space ι) i = (starRingEnd ℂ) (m i) * (x : Space ι) i := by
  classical
  have h := (LinearPMap.adjoint_isFormalAdjoint (dense m)).symm (basis m i) x
  rw [op_basis, inner_smul_left] at h
  change (starRingEnd ℂ) (m i) *
    inner ℂ (lp.single (E := fun _ : ι => ℂ) 2 i 1) (x : Space ι) =
    inner ℂ (lp.single (E := fun _ : ι => ℂ) 2 i 1) ((op m).adjoint x) at h
  rw [lp.inner_single_left, lp.inner_single_left] at h
  simpa only [RCLike.inner_apply', map_one, one_mul] using h.symm

/-- The true Hilbert space adjoint is multiplication by the conjugate
symbol on its entire natural domain. Equality includes the domains. -/
theorem adjoint_op (m : ι → ℂ) :
    (op m).adjoint = op (fun i => (starRingEnd ℂ) (m i)) := by
  have h := LinearPMap.IsFormalAdjoint.le_adjoint (dense m) (formal_conj m)
  refine (LinearPMap.eq_of_le_of_domain_eq h (le_antisymm h.1 ?_)).symm
  intro x hx
  let y : (op m).adjoint.domain := ⟨x, hx⟩
  have he : (fun i => (starRingEnd ℂ) (m i) * x i) =
      ⇑((op m).adjoint y : Space ι) := funext fun i => (adjoint_apply m y i).symm
  change Memℓp (fun i => (starRingEnd ℂ) (m i) * x i) 2
  rw [he]
  exact ((op m).adjoint y).2

/-- Closedness holds for every complex symbol, without a reality hypothesis. -/
theorem isClosed_op (m : ι → ℂ) : (op m).IsClosed := by
  have h := LinearPMap.adjoint_isClosed (dense (fun i => (starRingEnd ℂ) (m i)))
  rw [adjoint_op] at h
  simpa only [starRingEnd_self_apply] using h

/-- For the maximal diagonal domain the operator is self-adjoint precisely
when each symbol value is real. -/
theorem selfAdjoint_iff (m : ι → ℂ) :
    IsSelfAdjoint (op m) ↔ ∀ i, (m i).im = 0 := by
  rw [LinearPMap.isSelfAdjoint_def]
  constructor
  · intro h
    have hs := LinearPMap.adjoint_isFormalAdjoint (dense m)
    rw [h] at hs
    exact (symmetric_iff m).mp hs
  · intro hr
    have he : (fun i => (starRingEnd ℂ) (m i)) = m :=
      funext fun i => Complex.conj_eq_iff_im.mpr (hr i)
    rw [adjoint_op, he]

/-- Even for a nonreal symbol the original and adjoint domains agree. -/
theorem adjoint_domain (m : ι → ℂ) : (op m).adjoint.domain = (op m).domain := by
  rw [adjoint_op]
  ext x
  rw [mem_domain, mem_domain]
  constructor <;> intro h <;> apply Memℓp.mono' h <;> intro i <;> simp

/-- The coordinate vectors form an operator core. Finite truncations approximate
both the input and its image, even for an unbounded symbol. -/
theorem graph_core (m : ι → ℂ) [DecidableEq ι] :
    (Submodule.span ℂ (Set.range (fun i : ι =>
      ((basis m i : Space ι), m i • (basis m i : Space ι))))).topologicalClosure =
      (op m).graph := by
  let g (i : ι) : Space ι × Space ι :=
    ((basis m i : Space ι), m i • (basis m i : Space ι))
  let V := Submodule.span ℂ (Set.range g)
  apply le_antisymm
  · apply Submodule.topologicalClosure_minimal _ _ (isClosed_op m)
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    change ((basis m i : Space ι), m i • (basis m i : Space ι)) ∈ (op m).graph
    rw [← op_basis]
    exact (op m).mem_graph (basis m i)
  · intro p hp
    obtain ⟨x, rfl⟩ := ((op m).mem_graph_iff').mp hp
    have htop : (2 : ENNReal) ≠ ⊤ := by norm_num
    have hsum := (lp.hasSum_single htop (x : Space ι)).prodMk
      (lp.hasSum_single htop (op m x))
    change ((x : Space ι), op m x) ∈ closure (V : Set (Space ι × Space ι))
    apply mem_closure_of_tendsto hsum
    apply Filter.Eventually.of_forall
    intro s
    apply V.sum_mem
    intro i _
    have hgi : g i ∈ V := Submodule.subset_span ⟨i, rfl⟩
    have eq : ((x : Space ι) i) • g i =
        (lp.single (E := fun _ : ι => ℂ) 2 i ((x : Space ι) i),
          lp.single (E := fun _ : ι => ℂ) 2 i ((op m x) i)) := by
      change ((x : Space ι) i • lp.single (E := fun _ : ι => ℂ) 2 i 1,
        (x : Space ι) i • m i • lp.single (E := fun _ : ι => ℂ) 2 i 1) = _
      rw [op_apply, smul_smul, ← lp.single_smul, ← lp.single_smul]
      simp only [smul_eq_mul, mul_one]
      rw [mul_comm ((x : Space ι) i) (m i)]
    exact eq ▸ V.smul_mem ((x : Space ι) i) hgi

/-- The prescribed coordinate eigenpairs determine a closed symmetric
realization uniquely. A claim about the whole Hilbert basis is stronger
than the existence of an unspecified eigenvector for each zero. -/
theorem unique_closed_symmetric (m : ι → ℂ) [DecidableEq ι]
    (T : Space ι →ₗ.[ℂ] Space ι) (hcl : T.IsClosed) (hs : T.IsFormalAdjoint T)
    (he : ∀ i, ((basis m i : Space ι), m i • (basis m i : Space ι)) ∈ T.graph) :
    T = op m := by
  have hle : op m ≤ T := by
    apply LinearPMap.le_of_le_graph
    rw [← graph_core]
    apply Submodule.topologicalClosure_minimal _ _ hcl
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact he i
  have hformal : (op m).IsFormalAdjoint T := by
    intro x y
    obtain ⟨z, hx, hz⟩ := LinearPMap.exists_of_le hle x
    rw [hz, hx]
    exact hs z y
  have hsym : (op m).IsFormalAdjoint (op m) := by
    intro x y
    obtain ⟨z, hy, hz⟩ := LinearPMap.exists_of_le hle y
    rw [hz, hy]
    exact hformal x z
  have heq := LinearPMap.isSelfAdjoint_def.mp
    ((selfAdjoint_iff m).mpr ((symmetric_iff m).mp hsym))
  exact le_antisymm ((LinearPMap.IsFormalAdjoint.le_adjoint (dense m) hformal).trans
    heq.le) hle

/-- Eigenvalues of a partial operator, with domain membership explicit. -/
def HasPoint (T : Space ι →ₗ.[ℂ] Space ι) (μ : ℂ) : Prop :=
  ∃ v : T.domain, (v : Space ι) ≠ 0 ∧ (T v : Space ι) = μ • (v : Space ι)

/-- Each nonzero coordinate of an eigenvector forces the value of the symbol there. -/
theorem support_of_eigen {m : ι → ℂ} {μ : ℂ} {v : (op m).domain}
    (he : (op m v : Space ι) = μ • (v : Space ι)) {i : ι}
    (hi : (v : Space ι) i ≠ 0) : m i = μ := by
  have h := congrArg (fun f : Space ι => f i) he
  exact mul_right_cancel₀ hi (show m i * (v : Space ι) i = μ * (v : Space ι) i from h)

/-- No extra point eigenvalues, even for a complex multiplier. -/
theorem point_iff (m : ι → ℂ) (μ : ℂ) : HasPoint (op m) μ ↔ ∃ i, m i = μ := by
  classical
  constructor
  · rintro ⟨v, hv, he⟩
    by_contra h
    apply hv
    apply lp.ext
    funext i
    by_contra hi
    exact h ⟨i, support_of_eigen he hi⟩
  · rintro ⟨i, rfl⟩
    exact ⟨basis m i, basis_ne m i, op_basis m i⟩

/-- With an injective symbol each eigenspace is one coordinate line. -/
theorem eigen_line (m : ι → ℂ) (hm : Function.Injective m)
    (i : ι) [DecidableEq ι] (v : (op m).domain)
    (he : (op m v : Space ι) = m i • (v : Space ι)) :
    (v : Space ι) = (v : Space ι) i • (basis m i : Space ι) := by
  apply lp.ext
  funext j
  change (v : Space ι) j = (v : Space ι) i * (lp.single 2 i (1 : ℂ) : Space ι) j
  by_cases h : j = i
  · subst j
    rw [lp.single_apply_self, mul_one]
  · rw [lp.single_apply_ne _ _ _ h, mul_zero]
    by_contra hn
    exact h (hm (support_of_eigen he hn))

end Diagonal

open Diagonal

/-- The input zeros are indexed by location, with no multiplicity data. -/
noncomputable def heightSymbol (z : NontrivialZero) : ℂ :=
  -Complex.I * (z.1 - 1 / 2)

/-- This partial operator exists without a hypothesis on zero locations. -/
noncomputable def zeroOperator : Space NontrivialZero →ₗ.[ℂ] Space NontrivialZero :=
  op heightSymbol

theorem heightSymbol_re (z : NontrivialZero) : (heightSymbol z).re = z.1.im := by
  simp [heightSymbol, Complex.mul_re]

theorem heightSymbol_im (z : NontrivialZero) : (heightSymbol z).im = 1/2 - z.1.re := by
  have hr : ((1:ℂ)/2).re = 1/2 := by norm_num
  simp only [heightSymbol, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.I_re,
    Complex.I_im, Complex.sub_re, hr]
  ring

theorem heightSymbol_injective : Function.Injective heightSymbol := by
  intro z w h
  apply Subtype.ext
  have hc : z.1 - 1/2 = w.1 - 1/2 :=
    mul_left_cancel₀ (neg_ne_zero.mpr Complex.I_ne_zero) h
  exact sub_left_inj.mp hc

theorem heightSymbol_real_iff :
    (∀ z : NontrivialZero, (heightSymbol z).im = 0) ↔ RiemannHypothesis := by
  constructor
  · intro h s hz ht h1
    let z : NontrivialZero := ⟨s,hz,ht,h1⟩
    exact (sub_eq_zero.mp ((heightSymbol_im z).symm.trans (h z))).symm
  · intro h z
    rw [heightSymbol_im, h z.1 z.2.1 z.2.2.1 z.2.2.2, sub_self]

theorem zeroOperator_symmetric_iff :
    zeroOperator.IsFormalAdjoint zeroOperator ↔ RiemannHypothesis :=
  (symmetric_iff heightSymbol).trans heightSymbol_real_iff

/-- Exact point spectrum. Each complex parameter comes from a unique zero location. -/
theorem zeroOperator_point_iff (μ : ℂ) :
    HasPoint zeroOperator μ ↔ ∃! z : NontrivialZero, heightSymbol z = μ := by
  rw [zeroOperator, point_iff]
  constructor
  · rintro ⟨z,hz⟩
    exact ⟨z,hz,fun w hw => heightSymbol_injective (hw.trans hz.symm)⟩
  · exact ExistsUnique.exists

/-- This multiplicity-one statement concerns the model only. -/
theorem zeroOperator_eigen_line (z : NontrivialZero) [DecidableEq NontrivialZero]
    (v : zeroOperator.domain)
    (h : (zeroOperator v : Space NontrivialZero) = heightSymbol z • (v : Space NontrivialZero)) :
    (v : Space NontrivialZero) =
      (v : Space NontrivialZero) z • (lp.single 2 z (1:ℂ) : Space NontrivialZero) :=
  eigen_line heightSymbol heightSymbol_injective z v h

/-- Package the fixed diagonal operator using precisely the RH hypothesis.
The density, domain and point-eigenvector data are independent of that hypothesis. -/
noncomputable def canonicalSystem (h : RiemannHypothesis) :
    BrockianSystem (lp (fun _ : NontrivialZero => ℂ) 2) where
  T := zeroOperator
  dense_domain := dense heightSymbol
  symm := zeroOperator_symmetric_iff.mpr h
  spectrum_real := fun _ _ hv he =>
    symmetric_eigenvalue_im_zero (zeroOperator_symmetric_iff.mpr h) hv he
  eigen_of_zero := by
    classical
    intro s hz ht h1
    let z : NontrivialZero := ⟨s,hz,ht,h1⟩
    exact ⟨basis heightSymbol z, basis_ne heightSymbol z, op_basis heightSymbol z⟩

/-- **Target 1 — the Riemann Hypothesis produces a `BrockianSystem`.**

On the Hilbert space `ℓ²` indexed by the nontrivial zeros, there is a densely defined
symmetric operator whose point spectrum realizes every nontrivial zero `s` at the eigenvalue
`-i(s - 1/2)`. This is the converse of `RH_of_BrockianSystem` for this Hilbert space.

The construction uses the zero set as input. The reverse implication
is the original `RH_of_BrockianSystem`. -/
theorem brockianSystem_of_riemannHypothesis (h : RiemannHypothesis) :
    Nonempty (BrockianSystem (lp (fun _ : NontrivialZero => ℂ) 2)) := by
  exact ⟨canonicalSystem h⟩

/-- **Target 2 — Gate-0 as an equivalence.** A `BrockianSystem` on `ℓ²(nontrivial zeros)`
exists if and only if the Riemann Hypothesis holds (as Mathlib states it).

The forward direction applies `RH_of_BrockianSystem` to the witness.
The reverse direction uses `brockianSystem_of_riemannHypothesis`. -/
theorem nonempty_brockianSystem_iff_riemannHypothesis :
    Nonempty (BrockianSystem (lp (fun _ : NontrivialZero => ℂ) 2)) ↔ RiemannHypothesis := by
  exact ⟨fun ⟨B⟩ => RH_of_BrockianSystem B, brockianSystem_of_riemannHypothesis⟩

/-! ## Exact zero correspondence and reflection

The repository defines ξ by a pointwise product. It therefore has zeros at 0
and 1 from the polynomial factor and Lean's totalized values. We explicitly
remove both points. All results in this section are independent of RH. -/

private theorem zeta_zero_of_xi_away {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1)
    (hξ : riemannXi s = 0) : riemannZeta s = 0 := by
  have hΛ : completedRiemannZeta s = 0 :=
    (mul_eq_zero.mp hξ).resolve_left (mul_ne_zero hs0 (sub_ne_zero.mpr hs1))
  rw [riemannZeta_def_of_ne_zero hs0, hΛ, zero_div]

/-- Every ξ-zero away from the two endpoint artifacts lies in the open
critical strip. Reflect the left half-plane into the zero-free right side. -/
theorem riemannXi_zero_critical_strip {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1)
    (hξ : riemannXi s = 0) : 0 < s.re ∧ s.re < 1 := by
  have hz := zeta_zero_of_xi_away hs0 hs1 hξ
  have h₀ : 1 - s ≠ 0 := sub_ne_zero.mpr hs1.symm
  have h₁ : 1 - s ≠ 1 := by simpa using hs0
  have hz' := zeta_zero_of_xi_away h₀ h₁
    (Brockian.RiemannXiFunctionalEquation.riemannXi_one_sub_eq_zero hξ)
  have hlt : (1 - s).re < 1 :=
    lt_of_not_ge (fun h => riemannZeta_ne_zero_of_one_le_re h hz')
  rw [Complex.sub_re, Complex.one_re] at hlt
  exact ⟨by linarith, lt_of_not_ge (fun h => riemannZeta_ne_zero_of_one_le_re h hz)⟩

/-- The converse to the scaffold's unconditional ξ-bridge, with the exact
three hypotheses used by Mathlib's RiemannHypothesis. -/
theorem riemannXi_zero_iff_nontrivial {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    riemannXi s = 0 ↔
      riemannZeta s = 0 ∧ (¬ ∃ n : ℕ, s = -2 * ((n : ℂ) + 1)) ∧ s ≠ 1 := by
  constructor
  · intro hξ
    refine ⟨zeta_zero_of_xi_away hs0 hs1 hξ, ?_, hs1⟩
    have hpos := (riemannXi_zero_critical_strip hs0 hs1 hξ).1
    rintro ⟨n, hn⟩
    rw [hn] at hpos
    norm_num at hpos
    linarith [Nat.cast_nonneg (α := ℝ) n]
  · rintro ⟨hz, htriv, hne⟩
    exact riemannXi_eq_zero_of_nontrivial_zeta_zero hz htriv hne

/-- The scaffold's ξ criterion and Mathlib's RH are logically equivalent. -/
theorem riemannHypothesis_iff_forall_xi_zero :
    RiemannHypothesis ↔
      ∀ s : ℂ, riemannXi s = 0 → s ≠ 0 → s ≠ 1 → s.re = 1 / 2 := by
  refine ⟨?_, RiemannHypothesis_of_forall_xi_zero⟩
  intro h s hξ hs0 hs1
  obtain ⟨hz, htriv, hne⟩ := (riemannXi_zero_iff_nontrivial hs0 hs1).mp hξ
  exact h s hz htriv hne

theorem nontrivialZero_ne_zero (z : NontrivialZero) : z.1 ≠ 0 := by
  intro h
  have hz := z.2.1
  rw [h, riemannZeta_zero] at hz
  norm_num at hz

theorem nontrivialZero_critical_strip (z : NontrivialZero) : 0 < z.1.re ∧ z.1.re < 1 :=
  riemannXi_zero_critical_strip (nontrivialZero_ne_zero z) z.2.2.2
    (riemannXi_eq_zero_of_nontrivial_zeta_zero z.2.1 z.2.2.1 z.2.2.2)

/-- Reflection preserves the actual ζ-zero index, without assuming RH. -/
theorem reflect_nontrivial_zero (z : NontrivialZero) :
    riemannZeta (1 - z.1) = 0 ∧ (¬ ∃ n : ℕ, 1 - z.1 = -2 * ((n : ℂ) + 1)) ∧
    1 - z.1 ≠ 1 := by
  have h₀ : 1 - z.1 ≠ 0 := sub_ne_zero.mpr z.2.2.2.symm
  have h₁ : 1 - z.1 ≠ 1 := by simpa using nontrivialZero_ne_zero z
  apply (riemannXi_zero_iff_nontrivial h₀ h₁).mp
  exact Brockian.RiemannXiFunctionalEquation.riemannXi_one_sub_eq_zero
    (riemannXi_eq_zero_of_nontrivial_zeta_zero z.2.1 z.2.2.1 z.2.2.2)

/-- Functional-equation permutation of the zero indices. -/
noncomputable def zeroReflection : Equiv.Perm NontrivialZero where
  toFun z := ⟨1 - z.1, reflect_nontrivial_zero z⟩
  invFun z := ⟨1 - z.1, reflect_nontrivial_zero z⟩
  left_inv z := Subtype.ext (sub_sub_cancel 1 z.1)
  right_inv z := Subtype.ext (sub_sub_cancel 1 z.1)

theorem zeroReflection_val (z : NontrivialZero) :
    (zeroReflection z).1 = 1 - z.1 := rfl

theorem zeroReflection_involutive : Function.Involutive zeroReflection :=
  fun z => Subtype.ext (sub_sub_cancel 1 z.1)

/-- Reflection always acts on nontrivial zeros. Its agreement with complex
conjugation at every such zero is precisely RH. -/
theorem riemannHypothesis_iff_zeroReflection_conj :
    RiemannHypothesis ↔ ∀ z : NontrivialZero,
      (zeroReflection z).1 = (starRingEnd ℂ) z.1 := by
  constructor
  · intro h z
    have hre := h z.1 z.2.1 z.2.2.1 z.2.2.2
    rw [zeroReflection_val]
    apply Complex.ext
    · rw [Complex.sub_re, Complex.one_re, Complex.conj_re]
      linarith
    · rw [Complex.sub_im, Complex.one_im, Complex.conj_im, zero_sub]
  · intro h s hz htriv hs1
    have hh : 1 - s = (starRingEnd ℂ) s := h ⟨s, hz, htriv, hs1⟩
    have hre := congrArg Complex.re hh
    rw [Complex.sub_re, Complex.one_re, Complex.conj_re] at hre
    linarith

/-- Zeros in any bounded height window form a finite set of indices. This
counts distinct locations, without assigning any analytic multiplicity. -/
theorem finite_height_window (R : ℝ) :
    Set.Finite {z : NontrivialZero | |z.1.im| ≤ R} := by
  let loc : NontrivialZero → ℂ := fun z => z.1
  have inj : Function.Injective loc := fun _ _ h => Subtype.ext h
  have hf := (isCompact_closedBall (0 : ℂ) (1+R)).inter_riemannZetaZeros_finite
  refine (hf.preimage inj.injOn).subset ?_
  intro z hz
  change |z.1.im| ≤ R at hz
  change z.1 ∈ Metric.closedBall (0 : ℂ) (1+R) ∩ riemannZetaZeros
  refine ⟨?_, z.2.1⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  obtain ⟨hpos, hlt⟩ := nontrivialZero_critical_strip z
  refine (Complex.norm_le_abs_re_add_abs_im z.1).trans ?_
  rw [abs_of_pos hpos]
  exact add_le_add hlt.le hz

/-- The diagonal model's index type is countable without any RH assumption. -/
theorem countable_nontrivialZero : Countable NontrivialZero := by
  apply Set.countable_univ_iff.mp
  let W : ℕ → Set NontrivialZero := fun n => {z | |z.1.im| ≤ (n : ℝ)}
  have hw : (⋃ n, W n).Countable :=
    Set.countable_iUnion (fun n => (finite_height_window (n : ℝ)).countable)
  refine hw.mono ?_
  intro z _
  obtain ⟨n, hn⟩ := exists_nat_gt |z.1.im|
  exact Set.mem_iUnion.mpr ⟨n, hn.le⟩

/-- The fixed diagonal operator is self-adjoint exactly under RH. -/
theorem zeroOperator_selfAdjoint_iff :
    IsSelfAdjoint zeroOperator ↔ RiemannHypothesis :=
  (selfAdjoint_iff heightSymbol).trans heightSymbol_real_iff

theorem zeroOperator_isClosed : zeroOperator.IsClosed := isClosed_op heightSymbol

/-- One explicit obstruction suffices to disprove both forms of symmetry. -/
theorem zeroOperator_not_symmetric_iff :
    ¬ zeroOperator.IsFormalAdjoint zeroOperator ↔
      ∃ z : NontrivialZero, z.1.re ≠ 1/2 := by
  rw [zeroOperator, symmetric_iff]
  push Not
  apply exists_congr
  intro z
  rw [heightSymbol_im, sub_ne_zero, ne_comm]

/-- The reflection from the functional equation negates the full complex
eigenvalue, even without spectral reality. -/
theorem heightSymbol_reflect (z : NontrivialZero) :
    heightSymbol (zeroReflection z) = -heightSymbol z := by
  unfold heightSymbol
  rw [zeroReflection_val]
  ring

theorem point_neg_iff (μ : ℂ) : HasPoint zeroOperator (-μ) ↔ HasPoint zeroOperator μ := by
  simp only [zeroOperator, point_iff]
  constructor
  · rintro ⟨z,h⟩
    exact ⟨zeroReflection z, by rw [heightSymbol_reflect,h,neg_neg]⟩
  · rintro ⟨z,h⟩
    exact ⟨zeroReflection z, by rw [heightSymbol_reflect,h]⟩

/-- In a bounded window of real parts, only finitely many complex point
eigenvalues occur. The window does not assume that the eigenvalues are real. -/
theorem finite_point_window (R : ℝ) :
    Set.Finite {μ : ℂ | HasPoint zeroOperator μ ∧ |μ.re| ≤ R} := by
  apply ((finite_height_window R).image heightSymbol).subset
  rintro μ ⟨hμ,hR⟩
  obtain ⟨z,hz,_⟩ := (zeroOperator_point_iff μ).mp hμ
  refine ⟨z,?_,hz⟩
  change |z.1.im| ≤ R
  rwa [← heightSymbol_re, hz]

/-- The zero-indexed model counts distinct locations. A repeated analytic
zero has only one index in this particular Hilbert space. -/
theorem point_count_eq (R : ℝ) :
    Set.ncard {μ : ℂ | HasPoint zeroOperator μ ∧ |μ.re| ≤ R} =
    Set.ncard {z : NontrivialZero | |z.1.im| ≤ R} := by
  have he : {μ : ℂ | HasPoint zeroOperator μ ∧ |μ.re| ≤ R} =
      heightSymbol '' {z : NontrivialZero | |z.1.im| ≤ R} := by
    ext μ
    constructor
    · rintro ⟨hm,hR⟩
      obtain ⟨z,hz,_⟩ := (zeroOperator_point_iff μ).mp hm
      refine ⟨z,?_,hz⟩
      change |z.1.im| ≤ R
      rwa [← heightSymbol_re, hz]
    · rintro ⟨z,hz,rfl⟩
      exact ⟨(point_iff _ _).mpr ⟨z,rfl⟩, by rw [heightSymbol_re]; exact hz⟩
  rw [he]
  exact Set.ncard_image_of_injective _ heightSymbol_injective

/-- Reindex a square-summable family by the involution z ↦ 1 − z. -/
private noncomputable def reflectVector (x : Space NontrivialZero) :
    Space NontrivialZero :=
  ⟨fun i => x (zeroReflection i), by
   have hp : 0 < (2 : ENNReal).toReal := by norm_num
   apply (memℓp_gen_iff hp).mpr
   exact zeroReflection.summable_iff.mpr ((memℓp_gen_iff hp).mp x.property)⟩

private theorem reflectVector_twice (x : Space NontrivialZero) :
    reflectVector (reflectVector x) = x := by
  apply lp.ext
  funext i
  exact congrArg (fun j => x j) (zeroReflection_involutive i)

/-- The functional equation induces a complex-linear unitary on the
zero-indexed space, without any hypothesis about the critical line. -/
noncomputable def reflectionUnitary :
    Space NontrivialZero ≃ₗᵢ[ℂ] Space NontrivialZero where
  toFun := reflectVector
  invFun := reflectVector
  left_inv := reflectVector_twice
  right_inv := reflectVector_twice
  map_add' := by intro x y; apply lp.ext; funext i; rfl
  map_smul' := by intro a x; apply lp.ext; funext i; rfl
  norm_map' := by
    intro x
    have hp : 0 < (2 : ENNReal).toReal := by norm_num
    change ‖reflectVector x‖ = ‖x‖
    rw [lp.norm_eq_tsum_rpow hp, lp.norm_eq_tsum_rpow hp x]
    exact congrArg (fun s : ℝ => s ^ (1 / (2 : ENNReal).toReal))
      (zeroReflection.tsum_eq (fun i => ‖x i‖ ^ (2 : ENNReal).toReal))

theorem reflectionUnitary_apply (x : Space NontrivialZero) (z : NontrivialZero) :
    reflectionUnitary x z = x (zeroReflection z) := rfl

theorem reflectionUnitary_involutive : Function.Involutive reflectionUnitary :=
  reflectVector_twice

/-- Anticommutation on the maximal operator domain. The reflected vector
belongs to that domain and the output reverses sign under reflection. -/
theorem reflection_anticommutes (x : zeroOperator.domain) :
    ∃ y : zeroOperator.domain,
      (y : Space NontrivialZero) = reflectionUnitary (x : Space NontrivialZero) ∧
      zeroOperator y = -reflectionUnitary (zeroOperator x) := by
  have he : (fun i => heightSymbol i * reflectionUnitary (x : Space NontrivialZero) i) =
      ⇑(-reflectionUnitary (zeroOperator x) : Space NontrivialZero) := by
    funext i
    change heightSymbol i * (x : Space NontrivialZero) (zeroReflection i) =
      -(heightSymbol (zeroReflection i) * (x : Space NontrivialZero) (zeroReflection i))
    rw [heightSymbol_reflect, neg_mul, neg_neg]
  have hm : reflectionUnitary (x : Space NontrivialZero) ∈ zeroOperator.domain := by
    apply (mem_domain heightSymbol _).mpr
    rw [he]
    exact (-reflectionUnitary (zeroOperator x) : Space NontrivialZero).property
  exact ⟨⟨_, hm⟩, rfl, lp.ext he⟩

theorem reflection_domain_iff (x : Space NontrivialZero) :
    reflectionUnitary x ∈ zeroOperator.domain ↔ x ∈ zeroOperator.domain := by
  have h (y : Space NontrivialZero) (hy : y ∈ zeroOperator.domain) :
      reflectionUnitary y ∈ zeroOperator.domain := by
    obtain ⟨v, hv, _⟩ := reflection_anticommutes ⟨y, hy⟩
    exact hv ▸ v.property
  exact ⟨fun hx => (reflectionUnitary_involutive x) ▸ h _ hx, h x⟩

/-! ## Compact multiplication by decaying coefficients -/
namespace Diagonal

/-- Pointwise domination by a multiple controls the full Hilbert norm. -/
private theorem diagonal_norm_le {ι : Type} (x y : lp (fun _ : ι => ℂ) 2)
    (C : ℝ) (hc : 0 ≤ C) (h : ∀ i, ‖y i‖ ≤ C * ‖x i‖) :
    ‖y‖ ≤ C * ‖x‖ := by
  have ha : ‖(C : ℂ)‖ = C := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc]
  calc
    ‖y‖ ≤ ‖(C : ℂ) • x‖ := by
      apply lp.norm_mono (by norm_num)
      intro i
      rw [lp.coeFn_smul, Pi.smul_apply, norm_smul, ha]
      exact h i
    _ = C * ‖x‖ := by rw [norm_smul, ha]

private theorem diagonal_clm {ι : Type} (r : ι → ℂ)
    (C : ℝ) (hc : 0 ≤ C) (h : ∀ i, ‖r i‖ ≤ C) :
    ∃ K : lp (fun _ : ι => ℂ) 2 →L[ℂ] lp (fun _ : ι => ℂ) 2,
      ∀ x i, (K x) i = r i * x i := by
  let H := lp (fun _ : ι => ℂ) 2
  have hmul (x : lp (fun _ : ι => ℂ) 2) : Memℓp (fun i => r i * x i) 2 := by
    refine Memℓp.mono' ((lp.memℓp x).const_smul (C : ℂ)) ?_
    intro i
    rw [Pi.smul_apply, norm_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc]
    exact mul_le_mul_of_nonneg_right (h i) (norm_nonneg _)
  let A : H →ₗ[ℂ] H := {
    toFun := fun x => ⟨_,hmul x⟩
    map_add' := by
      intro x y
      apply lp.ext
      funext i
      exact mul_add _ _ _
    map_smul' := by
      intro c x
      apply lp.ext
      funext i
      exact mul_left_comm _ _ _
  }
  have hA (x : H) : ‖A x‖ ≤ C * ‖x‖ := by
    apply diagonal_norm_le x (A x) C hc
    intro i
    change ‖r i * x i‖ ≤ _
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (h i) (norm_nonneg _)
  exact ⟨A.mkContinuous C hA, fun _ _ => rfl⟩

private theorem truncation_compact {ι : Type} [DecidableEq ι]
    (K : lp (fun _ : ι => ℂ) 2 →L[ℂ] lp (fun _ : ι => ℂ) 2) (s : Finset ι) :
    ∃ P : lp (fun _ : ι => ℂ) 2 →L[ℂ] lp (fun _ : ι => ℂ) 2,
      IsCompactOperator P ∧ ∀ x i, (P x) i = if i ∈ s then K x i else 0 := by
  let E := fun _ : ι => ℂ
  let A (i : ι) := lp.singleContinuousLinearMap ℂ E 2 i
  let B (i : ι) := (lp.evalCLM ℂ E 2 i).comp K
  let P (i : ι) := (A i).comp (B i)
  refine ⟨∑ i ∈ s, P i, ?_, ?_⟩
  · induction s using Finset.induction_on with
    | empty => rw [Finset.sum_empty]; exact isCompactOperator_zero
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi]
      have hpi : IsCompactOperator (P i) :=
        (isCompactOperator_of_locallyCompactSpace_dom (B i)).clm_comp (A i)
      exact hpi.add ih
  · intro x i
    rw [sum_apply]
    change (∑ j ∈ s, lp.single (E := E) 2 j (K x j)) i = _
    simp only [lp.coeFn_sum, Finset.sum_apply, lp.single_apply, Finset.sum_pi_single]

/-- A diagonal multiplier tending to zero off finite sets is compact.
Truncating at half the prescribed norm tolerance gives a finite sum of
compact maps through the scalar field. The index set need not be countable. -/
theorem compact_multiplier {ι : Type} (r : ι → ℂ)
    (hr : ∀ ε : ℝ, 0 < ε → Set.Finite {i | ε ≤ ‖r i‖}) :
    ∃ K : lp (fun _ : ι => ℂ) 2 →L[ℂ] lp (fun _ : ι => ℂ) 2,
      IsCompactOperator K ∧ ∀ x i, (K x) i = r i * x i := by
  classical
  let s := (hr 1 one_pos).toFinset
  let C := 1 + ∑ i ∈ s, ‖r i‖
  have h1 : 1 ≤ C := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  have hC (i : ι) : ‖r i‖ ≤ C := by
    by_cases h : 1 ≤ ‖r i‖
    · have hi : i ∈ s := Set.Finite.mem_toFinset _ |>.mpr h
      exact (Finset.single_le_sum (f := fun j => ‖r j‖)
        (fun _ _ => norm_nonneg _) hi).trans (le_add_of_nonneg_left zero_le_one)
    · exact (le_of_not_ge h).trans h1
  obtain ⟨K, hk⟩ := diagonal_clm r C (zero_le_one.trans h1) hC
  refine ⟨K, ?_, hk⟩
  apply closure_minimal (Set.Subset.refl _) isClosed_setOf_isCompactOperator (a := K)
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hp := half_pos hε
  let t := (hr _ hp).toFinset
  obtain ⟨P, hpcomp, hpval⟩ := truncation_compact K t
  refine ⟨P, hpcomp, ?_⟩
  rw [dist_eq_norm]
  apply lt_of_le_of_lt _ (half_lt_self hε)
  apply ContinuousLinearMap.opNorm_le_bound _ hp.le
  intro x
  apply diagonal_norm_le x _ (ε/2) hp.le
  intro i
  rw [sub_apply, lp.coeFn_sub, Pi.sub_apply, hpval]
  split_ifs with hi
  · rw [sub_self, norm_zero]; exact mul_nonneg hp.le (norm_nonneg _)
  · rw [sub_zero, hk, norm_mul]
    exact mul_le_mul_of_nonneg_right (le_of_not_ge (fun h => hi
      (Set.Finite.mem_toFinset _ |>.mpr h))) (norm_nonneg _)

end Diagonal

/-! ## Compact inverses of shifted operators

The right inverse has values in the actual domain. The left inverse acts
on every domain vector. This definition makes both identities explicit. -/
namespace Diagonal

variable {ι : Type}

def CompactInverseAt (T : Space ι →ₗ.[ℂ] Space ι) (μ : ℂ) : Prop :=
  ∃ K : Space ι →L[ℂ] Space ι, IsCompactOperator K ∧
    (∀ x : Space ι, ∃ y : T.domain,
      (y : Space ι) = K x ∧ T y - μ • (y : Space ι) = x) ∧
    ∀ y : T.domain, K (T y - μ • (y : Space ι)) = (y : Space ι)

theorem compactInverse_no_point {T : Space ι →ₗ.[ℂ] Space ι} {μ : ℂ}
    (h : CompactInverseAt T μ) : ¬ HasPoint T μ := by
  obtain ⟨K,_,_,hK⟩ := h
  rintro ⟨y,hy,he⟩
  have hh := hK y
  rw [he,sub_self,map_zero] at hh
  exact hy hh.symm

/-- A diagonal inverse whose entries vanish off finite sets is compact. -/
theorem inverse_of_decay (m : ι → ℂ) (μ : ℂ) (hne : ∀ i, m i ≠ μ)
    (hdec : ∀ ε : ℝ, 0 < ε → Set.Finite {i | ε ≤ ‖(m i - μ)⁻¹‖}) :
    CompactInverseAt (op m) μ := by
  obtain ⟨K,hc,hK⟩ := compact_multiplier (fun i => (m i - μ)⁻¹) hdec
  refine ⟨K,hc,?_,?_⟩
  · intro x
    have eq (i : ι) : (m i - μ) * K x i = x i := by
      rw [hK, ← mul_assoc, mul_inv_cancel₀ (sub_ne_zero.mpr (hne i)), one_mul]
    have hf : (fun i => m i * K x i) = ⇑(x + μ • K x) := by
      funext i
      rw [lp.coeFn_add, Pi.add_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
      exact (sub_eq_iff_eq_add.mp (by rw [← sub_mul]; exact eq i))
    have hm : K x ∈ (op m).domain := by
      rw [mem_domain, hf]
      exact (x + μ • K x).property
    refine ⟨⟨K x,hm⟩,rfl,?_⟩
    apply lp.ext
    funext i
    change m i * K x i - μ * K x i = x i
    rw [← sub_mul,eq]
  · intro y
    apply lp.ext
    funext i
    rw [hK, lp.coeFn_sub, Pi.sub_apply, op_apply, lp.coeFn_smul, Pi.smul_apply,
      smul_eq_mul, ← sub_mul, ← mul_assoc, inv_mul_cancel₀ (sub_ne_zero.mpr (hne i)), one_mul]

end Diagonal

/-- The only missing compact inverses are the actual eigenvalues. This
uses finite height windows and requires no hypothesis on the critical line. -/
theorem zeroOperator_compactInverse_iff (μ : ℂ) :
    CompactInverseAt zeroOperator μ ↔ ¬ HasPoint zeroOperator μ := by
  refine ⟨compactInverse_no_point, ?_⟩
  intro hn
  have hne : ∀ z, heightSymbol z ≠ μ := fun z hz =>
    hn ((point_iff heightSymbol μ).mpr ⟨z,hz⟩)
  apply inverse_of_decay heightSymbol μ hne
  intro ε hε
  apply (finite_height_window (ε⁻¹ + |μ.re|)).subset
  intro z hz
  change ε ≤ ‖(heightSymbol z - μ)⁻¹‖ at hz
  rw [norm_inv] at hz
  have h := (le_inv_comm₀ hε (norm_pos_iff.mpr (sub_ne_zero.mpr (hne z)))).mp hz
  change |z.1.im| ≤ ε⁻¹ + |μ.re|
  calc
    |z.1.im| = |(heightSymbol z - μ).re + μ.re| := by
      rw [Complex.sub_re,heightSymbol_re,sub_add_cancel]
    _ ≤ |(heightSymbol z - μ).re| + |μ.re| := abs_add_le _ _
    _ ≤ ε⁻¹ + |μ.re| := add_le_add_left ((Complex.abs_re_le_norm _).trans h) _

/-- An explicit resolvent point, independent of RH. -/
theorem zeroOperator_compactInverse_I :
    CompactInverseAt zeroOperator Complex.I := by
  rw [zeroOperator_compactInverse_iff, zeroOperator_point_iff]
  rintro ⟨z,hz,_⟩
  have hi := heightSymbol_im z
  rw [hz, Complex.I_im] at hi
  linarith only [hi, (nontrivialZero_critical_strip z).1]

/-- Absence of nonreal point eigenvalues is equivalent to compact
invertibility at every nonreal shift for this model. -/
theorem riemannHypothesis_iff_nonreal_resolvent :
    RiemannHypothesis ↔ ∀ μ : ℂ, μ.im ≠ 0 → CompactInverseAt zeroOperator μ := by
  rw [← heightSymbol_real_iff]
  constructor
  · intro hr μ hm
    rw [zeroOperator_compactInverse_iff, zeroOperator_point_iff]
    rintro ⟨z,rfl,_⟩
    exact hm (hr z)
  · intro h z
    by_contra hn
    exact compactInverse_no_point (h _ hn) ((point_iff heightSymbol _).mpr ⟨z,rfl⟩)

/-! ## Quantifying the difference from the adjoint -/

/-- Twice the horizontal displacement from the critical line is the size
of the diagonal difference between the operator and its adjoint. -/
theorem height_defect_norm (i : NontrivialZero) :
    ‖heightSymbol i - (starRingEnd ℂ) (heightSymbol i)‖ = 2 * |i.1.re - 1/2| := by
  rw [Complex.sub_conj, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_mul, heightSymbol_im, abs_sub_comm (1/2 : ℝ), abs_of_pos (by norm_num : (0 : ℝ) < 2)]

/-- A horizontal band condition on all nontrivial zeros is equivalent to
a bounded skew difference multiplier, with sharp factor two. -/
theorem zero_band_iff_defect (ε : ℝ) (hε : 0 ≤ ε) :
    (∀ z : NontrivialZero, |z.1.re - 1/2| ≤ ε) ↔
    ∃ K : Space NontrivialZero →L[ℂ] Space NontrivialZero, ‖K‖ ≤ 2 * ε ∧
      ∀ x i, K x i = (heightSymbol i - (starRingEnd ℂ) (heightSymbol i)) * x i := by
  constructor
  · intro h
    let r := fun i => heightSymbol i - (starRingEnd ℂ) (heightSymbol i)
    have hC : 0 ≤ 2 * ε := by positivity
    have hr (i : NontrivialZero) : ‖r i‖ ≤ 2 * ε := by
      unfold r
      rw [height_defect_norm]
      exact mul_le_mul_of_nonneg_left (h i) (by norm_num)
    obtain ⟨K,hK⟩ := diagonal_clm r (2 * ε) hC hr
    refine ⟨K, K.opNorm_le_bound hC ?_, hK⟩
    intro x
    apply diagonal_norm_le x (K x) _ hC
    intro i
    rw [hK, norm_mul]
    exact mul_le_mul_of_nonneg_right (hr i) (norm_nonneg _)
  · rintro ⟨K,hC,hK⟩ i
    classical
    let x : Space NontrivialZero := lp.single 2 i 1
    have hx : ‖x‖ = 1 := by
      unfold x
      rw [lp.norm_single (by norm_num), norm_one]
    have hi : x i = 1 := lp.single_apply_self _ _ _
    have h := (lp.norm_apply_le_norm (by norm_num) (K x) i).trans (K.le_opNorm x)
    rw [hK, hi, mul_one, height_defect_norm, hx, mul_one] at h
    linarith only [h, hC]

/-- On their common domain the bounded multiplier really is the
original operator minus its Hilbert space adjoint. -/
theorem height_defect_on_domain
    (K : Space NontrivialZero →L[ℂ] Space NontrivialZero)
    (hK : ∀ x i, K x i = (heightSymbol i - (starRingEnd ℂ) (heightSymbol i)) * x i)
    (x : zeroOperator.domain) (y : zeroOperator.adjoint.domain)
    (he : (x : Space NontrivialZero) = (y : Space NontrivialZero)) :
    K x = zeroOperator x - zeroOperator.adjoint y := by
  apply lp.ext
  funext i
  rw [hK, lp.coeFn_sub, Pi.sub_apply, sub_mul]
  have hy : (zeroOperator.adjoint y : Space NontrivialZero) i =
      (starRingEnd ℂ) (heightSymbol i) * (y : Space NontrivialZero) i :=
    adjoint_apply heightSymbol y i
  rw [hy, ← he]
  rfl

/-- The open critical strip supplies a global bound even without RH.
The displayed equality holds for every vector of the common domain. -/
theorem bounded_height_defect :
    ∃ K : Space NontrivialZero →L[ℂ] Space NontrivialZero, ‖K‖ ≤ 1 ∧
      ∀ x : zeroOperator.domain, ∃ y : zeroOperator.adjoint.domain,
        (x : Space NontrivialZero) = (y : Space NontrivialZero) ∧
        K x = zeroOperator x - zeroOperator.adjoint y := by
  have hb : ∀ z : NontrivialZero, |z.1.re - 1/2| ≤ 1/2 := by
    intro z
    obtain ⟨h₁, h₂⟩ := nontrivialZero_critical_strip z
    rw [abs_le]
    constructor <;> linarith
  obtain ⟨K, hn, hK⟩ := (zero_band_iff_defect (1/2) (by norm_num)).mp hb
  refine ⟨K, by linarith, ?_⟩
  intro x
  have hd : zeroOperator.adjoint.domain = zeroOperator.domain := adjoint_domain heightSymbol
  let y : zeroOperator.adjoint.domain := ⟨x, by rw [hd]; exact x.property⟩
  exact ⟨y, rfl, height_defect_on_domain K hK x y rfl⟩

end Brockian.RiemannScaffold
