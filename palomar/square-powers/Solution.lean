module
public import Mathlib
@[expose] public section
namespace SquarePower
open Matrix
open scoped Kronecker
noncomputable section

abbrev Mat (ι : Type) := Matrix (ι × ι) (ι × ι) ℂ
abbrev Small (ι : Type) := Matrix ι ι ℂ
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def pt (K : Mat ι) : Mat ι :=
  Matrix.of fun x y => K (x.1,y.2) (y.1,x.2)

def score (K : Mat ι) : ℂ :=
  let N := pt K * pt K⁻¹
  (N * N).trace

def act (A B C D : Small ι) (K : Mat ι) : Mat ι :=
  (A ⊗ₖ B) * K * (C ⊗ₖ D)

abbrev Words (ι : Type) (n : ℕ) := Fin n → ι

def grouped (n : ℕ) (K : Mat ι) : Mat (Words ι n) :=
  Matrix.of fun x y => ∏ i : Fin n, K (x.1 i, x.2 i) (y.1 i, y.2 i)

def W : Mat (Fin 2) :=
  Matrix.of fun i j => if i = j then 1 else if
    (i = (0,0) ∧ j = (1,1)) ∨ (i = (1,1) ∧ j = (0,0)) then 2 else 0

omit [DecidableEq ι] in
/-- Partial transpose interchanges the second legs and transposes them. -/
theorem pt_act (A B C D : Small ι) (K : Mat ι) :
    pt (act A B C D K) = (A ⊗ₖ Dᵀ) * pt K * (C ⊗ₖ Bᵀ) := by
  ext ⟨i,j⟩ ⟨k,l⟩
  simp only [pt, act, of_apply, Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_mul,
    kronecker_apply, transpose_apply]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  refine Finset.sum_congr rfl fun z _ => ?_
  ring

/-- An invertible output suffices for the trace invariant. -/
theorem score_act (A B C D : Small ι) (K : Mat ι) (h : IsUnit (act A B C D K).det) :
    score (act A B C D K) = score K := by
  have hu : IsUnit (A ⊗ₖ Dᵀ).det ∧ IsUnit (C ⊗ₖ Bᵀ).det := by
    simp only [act, det_mul, det_kronecker, det_transpose, IsUnit.mul_iff] at h ⊢
    exact ⟨⟨h.1.1.1, h.2.2⟩, ⟨h.2.1, h.1.1.2⟩⟩
  have hi : (act A B C D K)⁻¹ = act C⁻¹ D⁻¹ A⁻¹ B⁻¹ K⁻¹ := by
    simp only [act, Matrix.mul_inv_rev, inv_kronecker, Matrix.mul_assoc]
  have hcancel (U V X Y : Mat ι) (hu' : IsUnit U.det) (hv : IsUnit V.det) :
      (U * X * V * (V⁻¹ * Y * U⁻¹) * (U * X * V * (V⁻¹ * Y * U⁻¹))).trace =
        (X * Y * (X * Y)).trace := by
    have he : U * X * V * (V⁻¹ * Y * U⁻¹) = U * (X * Y) * U⁻¹ := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc _ V,
        Matrix.mul_nonsing_inv _ hv, Matrix.mul_one, Matrix.mul_assoc U X]
    rw [he, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc _ U⁻¹ U,
      Matrix.nonsing_inv_mul _ hu', Matrix.mul_one, Matrix.mul_assoc U, Matrix.trace_mul_cycle,
      Matrix.nonsing_inv_mul _ hu', Matrix.one_mul]
  unfold score
  dsimp only
  rw [hi, pt_act, pt_act, transpose_nonsing_inv, transpose_nonsing_inv,
    ← inv_kronecker, ← inv_kronecker]
  exact hcancel _ _ _ _ hu.1 hu.2

omit [DecidableEq ι] in
/-- A pair of words is equivalently a word of pairs. Summing the
coordinate products over words therefore factors into independent sums. -/
theorem grouped_sum (n : ℕ) (f : Fin n → ι × ι → ℂ) :
    (∑ x : Words ι n × Words ι n, ∏ i : Fin n, f i (x.1 i, x.2 i)) =
      ∏ i : Fin n, ∑ y : ι × ι, f i y := by
  rw [Fintype.prod_sum f]
  exact Fintype.sum_equiv
    (Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => ι) (fun _ => ι)).symm
    _ _ (fun _ => rfl)

omit [DecidableEq ι] in
/-- Grouping the tensor factors commutes with matrix multiplication. -/
theorem grouped_mul (n : ℕ) (K L : Mat ι) :
    grouped n (K * L) = grouped n K * grouped n L := by
  ext x y
  simp only [grouped, Matrix.of_apply, Matrix.mul_apply, ← Finset.prod_mul_distrib]
  exact (grouped_sum n (fun i z =>
    K (x.1 i, x.2 i) z * L z (y.1 i, y.2 i))).symm

omit [Fintype ι] in
theorem grouped_one (n : ℕ) : grouped n (1 : Mat ι) = 1 := by
  ext x y
  by_cases h : x = y
  · subst y
    simp [grouped]
  · have hd : ∃ i : Fin n, (x.1 i, x.2 i) ≠ (y.1 i, y.2 i) := by
      by_contra! he
      exact h (Prod.ext (funext fun i => congrArg Prod.fst (he i))
        (funext fun i => congrArg Prod.snd (he i)))
    obtain ⟨i, hi⟩ := hd
    rw [Matrix.one_apply_ne h]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (Matrix.one_apply_ne hi)

omit [Fintype ι] [DecidableEq ι] in
theorem grouped_pt (n : ℕ) (K : Mat ι) :
    pt (grouped n K) = grouped n (pt K) := by
  rfl

omit [DecidableEq ι] in
theorem grouped_trace (n : ℕ) (K : Mat ι) :
    (grouped n K).trace = K.trace ^ n := by
  have h := grouped_sum n (fun _ z => K z z)
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
  exact h

theorem grouped_right_inv (n : ℕ) (K : Mat ι) (hK : IsUnit K.det) :
    grouped n K * grouped n K⁻¹ = 1 := by
  rw [← grouped_mul, Matrix.mul_nonsing_inv K hK, grouped_one]

theorem grouped_unit (n : ℕ) (K : Mat ι) (hK : IsUnit K.det) :
    IsUnit (grouped n K).det := by
  apply IsUnit.of_mul_eq_one (grouped n K⁻¹).det
  rw [← Matrix.det_mul, grouped_right_inv n K hK, Matrix.det_one]

theorem grouped_inv (n : ℕ) (K : Mat ι) (hK : IsUnit K.det) :
    (grouped n K)⁻¹ = grouped n K⁻¹ :=
  Matrix.inv_eq_right_inv (grouped_right_inv n K hK)

/-- The score of the grouped tensor power is the power of the single-copy
score. This includes the empty tensor power. -/
theorem grouped_score (n : ℕ) (K : Mat ι) (hK : IsUnit K.det) :
    score (grouped n K) = score K ^ n := by
  simp only [score, grouped_inv n K hK, grouped_pt, ← grouped_mul, grouped_trace]

/-- The two off-diagonal corners of W form a 2 by 2 block with determinant -3. -/
def WInv : Mat (Fin 2) :=
  Matrix.of fun i j => if i = j then (if i.1 = i.2 then -(1 : ℂ) / 3 else 1)
    else if (i = (0,0) ∧ j = (1,1)) ∨ (i = (1,1) ∧ j = (0,0)) then 2 / 3 else 0

theorem W_mul_WInv : W * WInv = 1 := by
  ext ⟨i,j⟩ ⟨k,l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    norm_num [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, W, WInv, Matrix.one_apply]

theorem unit_W : IsUnit W.det := Matrix.isUnit_det_of_right_inverse W_mul_WInv

theorem score_W : score W = (76 : ℂ) / 3 := by
  unfold score
  rw [Matrix.inv_eq_right_inv W_mul_WInv]
  norm_num [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fintype.sum_prod_type,
    Fin.sum_univ_two, pt, W, WInv]

omit [Fintype ι] in
theorem pt_diagonal (d : ι × ι → ℂ) : pt (diagonal d) = diagonal d := by
  ext ⟨i,j⟩ ⟨k,l⟩
  by_cases h : j = l
  · subst l
    rfl
  · simp [pt, Matrix.diagonal_apply, h, Ne.symm h]

theorem unit_diag (d : ι × ι → ℂ) (hd : ∀ i, d i ≠ 0) :
    IsUnit (diagonal d).det := by
  rw [Matrix.det_diagonal]
  exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ => hd i)

theorem score_diag (d : ι × ι → ℂ) (hd : ∀ i, d i ≠ 0) :
    score (diagonal d) = (Fintype.card ι : ℂ)^2 := by
  have hi : pt (diagonal d)⁻¹ = (diagonal d)⁻¹ := by
    rw [Matrix.inv_diagonal, pt_diagonal]
  unfold score
  rw [hi, pt_diagonal, Matrix.mul_nonsing_inv _ (unit_diag d hd)]
  simp [Fintype.card_prod, pow_two]

def images (K : Mat ι) : Set (Mat ι) :=
  {Y | ∃ A B C D : Small ι, Y = act A B C D K}

theorem cont_det : Continuous (fun x : Mat ι => x.det) :=
  continuous_id.matrix_det

omit [Fintype ι] [DecidableEq ι] in
theorem cont_pt : Continuous (pt (ι := ι)) := by
  exact continuous_matrix fun i j => by
    simp only [pt, Matrix.of_apply]
    fun_prop

theorem cont_inv (K : Mat ι) (h : IsUnit K.det) :
    ContinuousAt (fun X : Mat ι => X⁻¹) K := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv]
  exact ((cont_det (ι := ι)).continuousAt.inv₀ h.ne_zero).smul
    (continuous_id.matrix_adjugate.continuousAt)

theorem cont_score (K : Mat ι) (h : IsUnit K.det) :
    ContinuousAt score K := by
  have hn : ContinuousAt (fun X : Mat ι => pt X * pt X⁻¹) K :=
    cont_pt.continuousAt.mul (cont_pt.continuousAt.comp (cont_inv K h))
  have ht : Continuous (fun X : Mat ι => X.trace) := continuous_id.matrix_trace
  exact ht.continuousAt.comp (hn.mul hn)

/-- Invertible targets lie in an open set on which the score is continuous. -/
theorem score_limit (K T : Mat ι) (hT : IsUnit T.det)
    (h : T ∈ closure (images K))
    (hinv : ∀ A B C D : Small ι, IsUnit (act A B C D K).det →
      score (act A B C D K) = score K) : score T = score K := by
  by_contra hne
  have h1 := (cont_score T hT).eventually_ne hne
  have h2 := (cont_det (ι := ι)).continuousAt.eventually_ne hT.ne_zero
  obtain ⟨Y, ⟨A, B, C, D, rfl⟩, h3, h4⟩ :=
    ((mem_closure_iff_frequently.mp h).and_eventually (h1.and h2)).exists
  exact h3 (hinv A B C D (isUnit_iff_ne_zero.mpr h4))

/-- The square of the Frobenius norm, expressed without square roots. -/
def energy (K : Mat ι) : ℝ := ∑ i, ∑ j, ‖K i j‖ ^ 2

section
omit [DecidableEq ι]

/-- The partial transpose only permutes the entries. -/
theorem energy_pt (K : Mat ι) : energy (pt K) = energy K := by
  let e : ((ι × ι) × (ι × ι)) ≃ ((ι × ι) × (ι × ι)) :=
    { toFun := fun p => ((p.1.1, p.2.2), (p.2.1, p.1.2))
      invFun := fun p => ((p.1.1, p.2.2), (p.2.1, p.1.2))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  unfold energy
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

/-- Cauchy–Schwarz applied to each row and column. -/
theorem energy_mul_le (A B : Mat ι) : energy (A * B) ≤ energy A * energy B := by
  calc
    _ ≤ ∑ i, ∑ j, (∑ k, ‖A i k‖ ^ 2) * (∑ k, ‖B k j‖ ^ 2) := by
      unfold energy
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      rw [Matrix.mul_apply]
      refine le_trans ?_ (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun k => ‖A i k‖) (fun k => ‖B k j‖))
      apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr
      simpa only [norm_mul] using norm_sum_le Finset.univ (fun k => A i k * B k j)
    _ = _ := by
      rw [← Finset.sum_mul_sum, Finset.sum_comm (f := fun i j => ‖B j i‖ ^ 2)]
      rfl

/-- Pair the (i,j) and (j,i) entries to bound the trace of the square. -/
theorem norm_trace_square_le_energy (N : Mat ι) :
    ‖(N * N).trace‖ ≤ energy N := by
  calc
    _ ≤ ∑ i, ∑ j, (‖N i j‖ ^ 2 + ‖N j i‖ ^ 2) / 2 := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [norm_mul]
      linarith only [two_mul_le_add_sq ‖N i j‖ ‖N j i‖]
    _ = _ := by
      simp only [← Finset.sum_div, Finset.sum_add_distrib]
      rw [Finset.sum_comm (f := fun i j => ‖N j i‖ ^ 2)]
      unfold energy
      ring

end

/-- The score is bounded by the squared Frobenius condition number on
invertible matrices. The estimate also holds for Lean's total inverse. -/
theorem score_bound (K : Mat ι) : ‖score K‖ ≤ energy K * energy K⁻¹ := by
  apply (norm_trace_square_le_energy (pt K * pt K⁻¹)).trans
  simpa only [energy_pt] using energy_mul_le (pt K) (pt K⁻¹)

theorem word_card (ι : Type) [Fintype ι] (n : ℕ) :
    Fintype.card (Words ι n) = Fintype.card ι ^ n := by simp [Words]

theorem moment_needed (K : Mat ι) (hK : IsUnit K.det) (n : ℕ)
    (d : Words ι n × Words ι n → ℂ) (hd : ∀ i, d i ≠ 0)
    (h : diagonal d ∈ closure (images (grouped n K))) :
    ((Fintype.card ι : ℝ) ^ 2) ^ n = ‖score K‖ ^ n := by
  have e := score_limit _ _ (unit_diag d hd) h (fun A B C D => score_act A B C D _)
  rw [score_diag d hd, grouped_score n K hK, word_card] at e
  have he := congrArg norm e
  simpa only [Nat.cast_pow, norm_pow, Complex.norm_natCast, ← pow_mul,
    Nat.mul_comm n 2] using he

theorem large_moment (K : Mat ι) (hK : IsUnit K.det)
    (hs : (Fintype.card ι : ℝ)^2 < ‖score K‖) (n : ℕ) (hn : 0 < n)
    (d : Words ι n × Words ι n → ℂ) (hd : ∀ i, d i ≠ 0) :
    diagonal d ∉ closure (images (grouped n K)) := by
  intro h
  exact (pow_lt_pow_left₀ hs (sq_nonneg _) hn.ne').ne (moment_needed K hK n d hd h)

/-- All n copies can be mixed independently at each of the four sites. -/
theorem binary_copies (n : ℕ) (hn : 0 < n)
    (d : Words (Fin 2) n × Words (Fin 2) n → ℂ) (hd : ∀ i, d i ≠ 0) :
    diagonal d ∉ closure (images (grouped n W)) := by
  apply large_moment W unit_W _ n hn d hd
  rw [score_W]
  norm_num [norm_div]

/-- The crossed pair of edges, using the same row and column grouping as W. -/
def swapMat (ι : Type) [DecidableEq ι] : Mat ι :=
  Matrix.of fun i j => if i.swap = j then 1 else 0

/-- The product of a pair in the row and a pair in the column. -/
def bell (ι : Type) [DecidableEq ι] : Mat ι :=
  Matrix.of fun i j => if i.1 = i.2 ∧ j.1 = j.2 then 1 else 0

/-- Eto's unflipped W on any finite alphabet. -/
def edgeSum (ι : Type) [DecidableEq ι] : Mat ι := swapMat ι + bell ι

section
variable (ι : Type) [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
theorem pt_swapMat : pt (swapMat ι) = bell ι := by
  ext ⟨i,j⟩ ⟨k,l⟩
  simp [pt, swapMat, bell, and_comm, eq_comm]

omit [Fintype ι] in
theorem pt_bell : pt (bell ι) = swapMat ι := by
  ext ⟨i,j⟩ ⟨k,l⟩
  simp [pt, swapMat, bell, and_comm, eq_comm]

theorem swap_mul_entry (Z : Mat ι) (i j : ι × ι) :
    (swapMat ι * Z) i j = Z i.swap j := by
  simp [Matrix.mul_apply, swapMat]

theorem swapMat_sq : swapMat ι * swapMat ι = 1 := by
  ext i j
  rw [swap_mul_entry]
  simp [swapMat, Matrix.one_apply]

theorem swapMat_bell : swapMat ι * bell ι = bell ι := by
  ext ⟨i,j⟩ ⟨k,l⟩
  rw [swap_mul_entry]
  simp [bell, eq_comm]

theorem bell_swapMat : bell ι * swapMat ι = bell ι := by
  have hs : (swapMat ι)ᵀ = swapMat ι := by
    ext ⟨i,j⟩ ⟨k,l⟩
    simp [swapMat, and_comm, eq_comm]
  have hb : (bell ι)ᵀ = bell ι := by
    ext i j
    simp [bell, and_comm]
  simpa only [transpose_mul, hs, hb] using congrArg Matrix.transpose (swapMat_bell ι)

theorem bell_sq : bell ι * bell ι = (Fintype.card ι : ℂ) • bell ι := by
  ext ⟨i,j⟩ ⟨k,l⟩
  by_cases h : i = j <;> by_cases g : k = l <;>
    simp [Matrix.mul_apply, bell, h, g, Fintype.sum_prod_type]

theorem trace_bell : (bell ι).trace = (Fintype.card ι : ℂ) := by
  unfold Matrix.trace
  rw [Fintype.sum_prod_type]
  simp [Matrix.diag, bell]

omit [DecidableEq ι] in
theorem card_add_one_ne : (Fintype.card ι : ℂ) + 1 ≠ 0 := by
  exact_mod_cast Nat.succ_ne_zero (Fintype.card ι)

theorem bell_count : bell ι + (Fintype.card ι : ℂ) • bell ι =
    ((Fintype.card ι : ℂ) + 1) • bell ι := by
  rw [add_smul, one_smul, add_comm]

theorem edge_mul_right :
    edgeSum ι * (swapMat ι - ((Fintype.card ι : ℂ) + 1)⁻¹ • bell ι) = 1 := by
  unfold edgeSum
  rw [mul_sub, mul_smul_comm, add_mul, add_mul, swapMat_sq, swapMat_bell,
    bell_swapMat, bell_sq, bell_count, inv_smul_smul₀ (card_add_one_ne ι), add_sub_cancel_right]

theorem edge_unit : IsUnit (edgeSum ι).det :=
  Matrix.isUnit_det_of_right_inverse (edge_mul_right ι)

theorem edge_product :
    pt (edgeSum ι) * pt (edgeSum ι)⁻¹ =
    (((Fintype.card ι : ℂ) + 1) - ((Fintype.card ι : ℂ) + 1)⁻¹) • bell ι -
      ((Fintype.card ι : ℂ) + 1)⁻¹ • (1 : Mat ι) := by
  have hp : pt (edgeSum ι) = edgeSum ι := by
    change pt (swapMat ι) + pt (bell ι) = swapMat ι + bell ι
    rw [pt_swapMat, pt_bell, add_comm]
  have hi : pt (edgeSum ι)⁻¹ = bell ι - ((Fintype.card ι : ℂ) + 1)⁻¹ • swapMat ι := by
    rw [Matrix.inv_eq_right_inv (edge_mul_right ι)]
    change pt (swapMat ι) - ((Fintype.card ι : ℂ) + 1)⁻¹ • pt (bell ι) = _
    rw [pt_swapMat, pt_bell]
  rw [hp, hi]
  unfold edgeSum
  rw [mul_sub, mul_smul_comm, add_mul, add_mul, swapMat_sq, swapMat_bell,
    bell_swapMat, bell_sq, bell_count, smul_add, sub_smul]
  abel

theorem edge_score :
    score (edgeSum ι) = ((Fintype.card ι : ℂ)^2 + Fintype.card ι - 1)^2 +
      ((Fintype.card ι : ℂ)^2 - 1) / ((Fintype.card ι : ℂ) + 1)^2 := by
  unfold score
  rw [edge_product]
  simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, bell_sq, mul_one, one_mul,
    Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, trace_bell, Matrix.trace_one,
    Fintype.card_prod, Nat.cast_mul]
  have hn := card_add_one_ne ι
  field_simp
  ring

end

open scoped Matrix.Norms.L2Operator

/-- The squared Frobenius norm is the sum of squared Euclidean column lengths. -/
theorem energy_bound (K : Mat ι) : energy K ≤ (Fintype.card ι : ℝ)^2 * ‖K‖ ^ 2 := by
  have hj (j : ι × ι) : ∑ i, ‖K i j‖ ^ 2 ≤ ‖K‖ ^ 2 := by
    have h := Matrix.l2_opNorm_mulVec K (PiLp.single 2 j (1 : ℂ))
    rw [PiLp.norm_single, norm_one, mul_one, PiLp.ofLp_single, Matrix.mulVec_single_one] at h
    have h2 := pow_le_pow_left₀ (norm_nonneg _) h 2
    rw [EuclideanSpace.norm_sq_eq] at h2
    exact h2
  unfold energy
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ _j : ι × ι, ‖K‖ ^ 2 := Finset.sum_le_sum fun j _ => hj j
    _ = _ := by simp [Fintype.card_prod, sq]

/-- Inside the open unit ball around the identity, the spectral norm
and inverse norm admit explicit bounds. -/
theorem near_one (K : Mat ι) (h : ‖K - 1‖ < 1) :
    IsUnit K.det ∧ ‖K‖ ≤ 1 + ‖K - 1‖ ∧ ‖K⁻¹‖ * (1 - ‖K - 1‖) ≤ 1 := by
  have hu : IsUnit K.det := by
    apply (Matrix.isUnit_iff_isUnit_det K).mp
    have hh := (Units.oneSub (1 - K) (by rw [norm_sub_rev]; exact h)).isUnit
    rwa [Units.val_oneSub, sub_sub_cancel] at hh
  have h1 : ‖(1 : Mat ι)‖ ≤ 1 := by
    cases isEmpty_or_nonempty ι with
    | inl he => rw [show (1 : Mat ι) = 0 from Subsingleton.elim _ _, norm_zero]; exact zero_le_one
    | inr _ => exact norm_one.le
  refine ⟨hu, ?_, ?_⟩
  · rw [add_comm]
    exact (norm_le_norm_sub_add K (1 : Mat ι)).trans (add_le_add le_rfl h1)
  · have hi : ‖K⁻¹‖ ≤ 1 + ‖K - 1‖ * ‖K⁻¹‖ := by
      calc
        _ = ‖1 - (K - 1) * K⁻¹‖ := by
          rw [sub_mul, Matrix.mul_nonsing_inv _ hu, one_mul, sub_sub_cancel]
        _ ≤ ‖(1 : Mat ι)‖ + ‖(K - 1) * K⁻¹‖ := norm_sub_le _ _
        _ ≤ _ := add_le_add h1 (norm_mul_le _ _)
    nlinarith

theorem energy_product_bound (Y : Mat ι) (h : ‖Y - 1‖ < 1) :
    ‖score Y‖ * (1 - ‖Y - 1‖)^2 ≤ (Fintype.card ι : ℝ)^4 * (1 + ‖Y - 1‖)^2 := by
  obtain ⟨_, hy, hi⟩ := near_one Y h
  have he : 0 ≤ energy Y⁻¹ := by unfold energy; positivity
  have hm := mul_le_mul (energy_bound Y) (energy_bound Y⁻¹) he (by positivity)
  have hs := (score_bound Y).trans hm
  calc
    _ ≤ ((Fintype.card ι : ℝ)^2 * ‖Y‖^2 * ((Fintype.card ι : ℝ)^2 * ‖Y⁻¹‖^2)) *
        (1 - ‖Y - 1‖)^2 := mul_le_mul_of_nonneg_right hs (sq_nonneg _)
    _ = (Fintype.card ι : ℝ)^4 * ‖Y‖^2 * (‖Y⁻¹‖ * (1 - ‖Y - 1‖))^2 := by ring
    _ ≤ (Fintype.card ι : ℝ)^4 * (1 + ‖Y - 1‖)^2 * (1:ℝ)^2 := by
      have hp := sub_nonneg.mpr h.le
      gcongr
    _ = _ := by ring

/-- The resulting lower bound increases to 1 when r is strictly larger than 1. -/
theorem quantitative (K : Mat ι) (hK : IsUnit K.det) (hq : 0 < Fintype.card ι)
    (r : ℝ) (hr : 0 ≤ r) (hs : r^2 * (Fintype.card ι : ℝ)^4 ≤ ‖score K‖)
    (n : ℕ) (Y : Mat (Words ι n)) (hy : Y ∈ images (grouped n K)) :
    (r^n - 1) / (r^n + 1) ≤ ‖Y - 1‖ := by
  let δ : ℝ := ‖Y - 1‖
  have hd : 0 ≤ δ := norm_nonneg _
  apply (div_le_iff₀ (by positivity : 0 < r^n + 1)).mpr
  change r^n - 1 ≤ δ * (r^n + 1)
  by_cases h : δ < 1
  · have hscore : score Y = score K ^ n := by
      have hu := (near_one Y h).1
      obtain ⟨A,B,C,D,rfl⟩ := hy
      rw [score_act A B C D _ hu, grouped_score n K hK]
    have he := energy_product_bound Y h
    rw [hscore, norm_pow, word_card, Nat.cast_pow] at he
    have hle := (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hs n)
      (sq_nonneg (1-δ))).trans he
    have hh : ((Fintype.card ι : ℝ)^n)^4 * (r^n * (1 - δ))^2 ≤
        ((Fintype.card ι : ℝ)^n)^4 * (1 + δ)^2 := by
      convert hle using 1
      simp only [mul_pow, ← pow_mul, Nat.mul_comm n 2, Nat.mul_comm n 4]
      ring
    have hh' := (le_of_mul_le_mul_left hh (by positivity))
    have hm := (sq_le_sq₀ (mul_nonneg (pow_nonneg hr _) (sub_nonneg.mpr h.le)) (by positivity)).mp hh'
    nlinarith only [hm]
  · have ht := mul_le_mul_of_nonneg_right (le_of_not_gt h) (show 0 ≤ r^n + 1 by positivity)
    linarith

theorem edge_lower (ι : Type) [Fintype ι] [DecidableEq ι] (hq : 2 ≤ Fintype.card ι) :
    ((Fintype.card ι : ℝ)^2 + Fintype.card ι - 1)^2 ≤ ‖score (edgeSum ι)‖ := by
  rw [edge_score]
  let q : ℝ := Fintype.card ι
  have h : 2 ≤ q := by unfold q; exact_mod_cast hq
  have hh : 0 ≤ (q^2 - 1) / (q+1)^2 := div_nonneg (by nlinarith) (sq_nonneg _)
  have hx : ((Fintype.card ι : ℂ)^2 + Fintype.card ι - 1)^2 +
      ((Fintype.card ι : ℂ)^2 - 1) / ((Fintype.card ι : ℂ) + 1)^2 =
      Complex.ofReal ((q^2 + q - 1)^2 + (q^2 - 1) / (q+1)^2) := by
    simp [q]
  rw [hx, Complex.norm_real, Real.norm_eq_abs]
  exact (le_add_of_nonneg_right hh).trans (le_abs_self _)

/-- Full-support diagonals are excluded from the closure for every positive power. -/
theorem edge_copies (ι : Type) [Fintype ι] [DecidableEq ι] (hq : 2 ≤ Fintype.card ι)
    (n : ℕ) (hn : 0 < n) (d : Words ι n × Words ι n → ℂ) (hd : ∀ i, d i ≠ 0) :
    diagonal d ∉ closure (images (grouped n (edgeSum ι))) := by
  apply large_moment (edgeSum ι) (edge_unit ι) _ n hn d hd
  apply lt_of_lt_of_le _ (edge_lower ι hq)
  have h : (2:ℝ) ≤ Fintype.card ι := by exact_mod_cast hq
  exact pow_lt_pow_left₀ (by nlinarith) (by positivity) (by decide)

def ratio (q : ℕ) : ℝ := ((q : ℝ)^2 + q - 1) / (q : ℝ)^2

theorem edge_gap (ι : Type) [Fintype ι] [DecidableEq ι] (hq : 2 ≤ Fintype.card ι)
    (n : ℕ) (Y : Mat (Words ι n)) (hy : Y ∈ images (grouped n (edgeSum ι))) :
    ((ratio (Fintype.card ι))^n - 1) / ((ratio (Fintype.card ι))^n + 1) ≤ ‖Y - 1‖ := by
  have h : (2:ℝ) ≤ Fintype.card ι := by exact_mod_cast hq
  have hpos : 0 < (Fintype.card ι : ℝ) := by linarith
  refine quantitative (edgeSum ι) (edge_unit ι) (by omega) _ ?_ ?_ n Y hy
  · unfold ratio
    exact div_nonneg (by nlinarith) (by positivity)
  · apply le_trans _ (edge_lower ι hq)
    unfold ratio
    apply le_of_eq
    field_simp

theorem binary_gap (n : ℕ) (Y : Mat (Words (Fin 2) n)) (hy : Y ∈ images (grouped n W)) :
    (((5:ℝ)/4)^n - 1) / (((5:ℝ)/4)^n + 1) ≤ ‖Y - 1‖ := by
  refine quantitative W unit_W (by simp) _ (by norm_num) ?_ n Y hy
  rw [score_W]
  norm_num [norm_div]

/-- The two binary alphabets encode signed differences, computed in the integers. -/
def diff {n : ℕ} (a b : Words (Fin 2) n) : Fin n → ℤ :=
  fun i => (a i).val - (b i).val

section
variable {n : ℕ} {α β : Type} [DecidableEq α] [DecidableEq β]

/-- Take exactly the rows and columns indexed by two lists of words. -/
def selectWords (a : α → Words (Fin 2) n) (b : β → Words (Fin 2) n) :
    Matrix (α × β) (α × β) ℂ :=
  (grouped n W).submatrix (fun p => (a p.1, b p.2)) (fun p => (a p.1, b p.2))

theorem support_diff (u v x y : Fin 2) :
    W (u,v) (x,y) ≠ 0 ↔ (u.val : ℤ) - v.val = (x.val : ℤ) - y.val := by
  fin_cases u <;> fin_cases v <;> fin_cases x <;> fin_cases y <;> norm_num [W, of_apply]

theorem code_iff (a : α → Words (Fin 2) n) (b : β → Words (Fin 2) n) :
    selectWords a b = 1 ↔ Function.Injective (fun p : α × β => diff (a p.1) (b p.2)) := by
  have hs (p q : α × β) : selectWords a b p q ≠ 0 ↔
      diff (a p.1) (b p.2) = diff (a q.1) (b q.2) := by
    simp only [selectWords, submatrix_apply, grouped, of_apply, Finset.prod_ne_zero_iff,
      Finset.mem_univ, forall_const, support_diff, diff, funext_iff]
  constructor
  · intro he p q h
    by_contra hne
    apply (hs p q).mpr h
    rw [he, Matrix.one_apply_ne hne]
  · intro h
    ext p q
    by_cases he : p = q
    · subst q
      simp [selectWords, grouped, W]
    · rw [Matrix.one_apply_ne he]
      exact not_not.mp (fun hn => he (h ((hs p q).mp hn)))

end

def leftCode : Fin 3 → Words (Fin 2) 2 := ![![0,0], ![0,1], ![1,0]]
def rightCode : Fin 2 → Words (Fin 2) 2 := ![![0,0], ![1,1]]

theorem six_labels : selectWords leftCode rightCode = 1 := by
  rw [code_iff]
  intro p q he
  have h0 := congrFun he 0
  have h1 := congrFun he 1
  obtain ⟨i,j⟩ := p
  obtain ⟨u,v⟩ := q
  fin_cases i <;> fin_cases j <;> fin_cases u <;> fin_cases v <;>
    first
    | rfl
    | (norm_num [leftCode, rightCode, diff] at h0; done)
    | norm_num [leftCode, rightCode, diff] at h1

end
end SquarePower

#print axioms SquarePower.pt_act
#print axioms SquarePower.score_act
#print axioms SquarePower.grouped_sum
#print axioms SquarePower.grouped_mul
#print axioms SquarePower.grouped_one
#print axioms SquarePower.grouped_pt
#print axioms SquarePower.grouped_trace
#print axioms SquarePower.grouped_right_inv
#print axioms SquarePower.grouped_unit
#print axioms SquarePower.grouped_inv
#print axioms SquarePower.grouped_score
#print axioms SquarePower.W_mul_WInv
#print axioms SquarePower.unit_W
#print axioms SquarePower.score_W
#print axioms SquarePower.pt_diagonal
#print axioms SquarePower.unit_diag
#print axioms SquarePower.score_diag
#print axioms SquarePower.cont_det
#print axioms SquarePower.cont_pt
#print axioms SquarePower.cont_inv
#print axioms SquarePower.cont_score
#print axioms SquarePower.score_limit
#print axioms SquarePower.energy_pt
#print axioms SquarePower.energy_mul_le
#print axioms SquarePower.norm_trace_square_le_energy
#print axioms SquarePower.score_bound
#print axioms SquarePower.word_card
#print axioms SquarePower.moment_needed
#print axioms SquarePower.large_moment
#print axioms SquarePower.binary_copies
#print axioms SquarePower.pt_swapMat
#print axioms SquarePower.pt_bell
#print axioms SquarePower.swap_mul_entry
#print axioms SquarePower.swapMat_sq
#print axioms SquarePower.swapMat_bell
#print axioms SquarePower.bell_swapMat
#print axioms SquarePower.bell_sq
#print axioms SquarePower.trace_bell
#print axioms SquarePower.card_add_one_ne
#print axioms SquarePower.bell_count
#print axioms SquarePower.edge_mul_right
#print axioms SquarePower.edge_unit
#print axioms SquarePower.edge_product
#print axioms SquarePower.edge_score
#print axioms SquarePower.energy_bound
#print axioms SquarePower.near_one
#print axioms SquarePower.energy_product_bound
#print axioms SquarePower.quantitative
#print axioms SquarePower.edge_lower
#print axioms SquarePower.edge_copies
#print axioms SquarePower.edge_gap
#print axioms SquarePower.binary_gap
#print axioms SquarePower.support_diff
#print axioms SquarePower.code_iff
#print axioms SquarePower.six_labels
