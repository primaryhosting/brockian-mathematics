module
public import PentagonCyclicBlocks
public import PentagonRootedProductMatrix

@[expose] public section

/-!
# Simple, disjoint pentagon factors for an active attachment

The pentagon's two nonzero spectral parameters give two square-free
characteristic factors. Their product is square-free, and its roots are
disjoint from the unshifted factor on a cyclic attachment. These are the
hypotheses for reading the active factors from multiplicity residues.
-/
namespace Brockian.PentagonCyclicFactors

open Matrix Polynomial
open Brockian.PentagonCyclicBlocks (DetectsEigenvectors)
open Brockian.PentagonRootedProductMatrix (charpoly_add_root_entry)

noncomputable section

/-- The smaller nonzero pentagon eigenvalue. -/
def low : ℝ := (5 - Real.sqrt 5) / 2
/-- The larger nonzero pentagon eigenvalue. -/
def high : ℝ := (5 + Real.sqrt 5) / 2

theorem low_pos : 0 < low := by
  have hr : Real.sqrt 5 ^ 2 = (5 : ℝ) := Real.sq_sqrt (by norm_num)
  have hm : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  unfold low
  nlinarith

theorem high_pos : 0 < high := by
  have hm : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  unfold high
  linarith

theorem low_ne_high : low ≠ high := by
  have hr : 0 < Real.sqrt 5 := Real.sqrt_pos.2 (by norm_num)
  unfold low high
  linarith

private theorem low_add_high : low + high = 5 := by
  unfold low high
  ring

private theorem low_mul_high : low * high = 5 := by
  have hr : Real.sqrt 5 ^ 2 = (5 : ℝ) := Real.sq_sqrt (by norm_num)
  unfold low high
  nlinarith

/-- The marked vertex is represented by its standard coordinate vector. -/
def mark {n : ℕ} (r : Fin (n + 1)) : Fin (n + 1) → ℝ := Pi.single r 1

private theorem update_mark {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (r : Fin (n + 1)) (μ : ℝ) :
    PentagonCyclicBlocks.update A (mark r) μ = A + Matrix.single r r μ := by
  ext i j
  simp only [PentagonCyclicBlocks.update, mark, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.vecMulVec_apply, Matrix.single_apply, Pi.single_apply]
  split_ifs <;> simp_all
  aesop

/-- The factor coming from each nonzero pentagon eigenvalue, taken once. -/
def pairedFactor (P Q : ℝ[X]) : ℝ[X] := P ^ 2 - 5 * P * Q + 5 * Q ^ 2

private theorem paired_factorization (P Q : ℝ[X]) :
    pairedFactor P Q = (P - C low * Q) * (P - C high * Q) := by
  have hsum : C low + C high = (5 : ℝ[X]) := by rw [← map_add, low_add_high, C_ofNat]
  have hprod : C low * C high = (5 : ℝ[X]) := by rw [← map_mul, low_mul_high, C_ofNat]
  calc
    pairedFactor P Q = P ^ 2 - (C low + C high) * P * Q + (C low * C high) * Q ^ 2 := by
      rw [hsum, hprod, pairedFactor]
    _ = _ := by ring

/-- The paired pentagon factor is the characteristic polynomial product of two root updates. -/
theorem paired_as_charpolys {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (r : Fin (n + 1)) :
    pairedFactor A.charpoly (A.submatrix r.succAbove r.succAbove).charpoly =
      (PentagonCyclicBlocks.update A (mark r) low).charpoly *
      (PentagonCyclicBlocks.update A (mark r) high).charpoly := by
  rw [paired_factorization, update_mark A r low, update_mark A r high,
    charpoly_add_root_entry, charpoly_add_root_entry]

/-- Both paired factors are monic, including for a noncyclic attachment. -/
theorem paired_factor_monic {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (r : Fin (n + 1)) :
    (pairedFactor A.charpoly (A.submatrix r.succAbove r.succAbove).charpoly).Monic := by
  rw [paired_as_charpolys]
  exact (Matrix.charpoly_monic _).mul (Matrix.charpoly_monic _)

private theorem roots_mul_paired {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (r : Fin (n + 1)) :
    (pairedFactor A.charpoly (A.submatrix r.succAbove r.succAbove).charpoly).roots =
      (PentagonCyclicBlocks.update A (mark r) low).charpoly.roots +
      (PentagonCyclicBlocks.update A (mark r) high).charpoly.roots := by
  rw [paired_as_charpolys, Polynomial.roots_mul]
  exact mul_ne_zero (Matrix.charpoly_monic _).ne_zero (Matrix.charpoly_monic _).ne_zero

/-- For a cyclic attachment, the two nonzero pentagon factors jointly have no repeated roots. -/
theorem paired_factor_nodup {n : ℕ} {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    {r : Fin (n + 1)} (hs : A.IsSymm) (h : DetectsEigenvectors A (mark r)) :
    (pairedFactor A.charpoly (A.submatrix r.succAbove r.succAbove).charpoly).roots.Nodup := by
  rw [roots_mul_paired, Multiset.nodup_add]
  exact ⟨PentagonCyclicBlocks.nodup_roots_update hs h low,
    PentagonCyclicBlocks.nodup_roots_update hs h high,
    PentagonCyclicBlocks.disjoint_roots_update hs h low_ne_high⟩

/-- For a cyclic attachment, the unshifted factor is simple. -/
theorem unshifted_nodup {n : ℕ} {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    {r : Fin (n + 1)} (hs : A.IsSymm) (h : DetectsEigenvectors A (mark r)) :
    A.charpoly.roots.Nodup := by
  simpa [PentagonCyclicBlocks.update] using PentagonCyclicBlocks.nodup_roots_update hs h 0

/-- For a cyclic attachment, the unshifted roots and the two nonzero factors are disjoint. -/
theorem paired_factor_disjoint {n : ℕ} {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    {r : Fin (n + 1)} (hs : A.IsSymm) (h : DetectsEigenvectors A (mark r)) :
    Disjoint A.charpoly.roots
      (pairedFactor A.charpoly (A.submatrix r.succAbove r.succAbove).charpoly).roots := by
  rw [roots_mul_paired, disjoint_comm, Multiset.disjoint_add_left]
  exact ⟨by simpa [PentagonCyclicBlocks.update] using
      PentagonCyclicBlocks.disjoint_roots_update hs h (ne_of_gt low_pos),
    by simpa [PentagonCyclicBlocks.update] using
      PentagonCyclicBlocks.disjoint_roots_update hs h (ne_of_gt high_pos)⟩

/-- Each pentagon factor over the reals splits completely. -/
theorem paired_factor_splits {n : ℕ} {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    {r : Fin (n + 1)} (hs : A.IsSymm) :
    (pairedFactor A.charpoly (A.submatrix r.succAbove r.succAbove).charpoly).Splits := by
  rw [paired_as_charpolys]
  have hUpdate (t : ℝ) : (PentagonCyclicBlocks.update A (mark r) t).IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm, update_mark]
    apply Matrix.IsSymm.ext
    intro i j
    rw [Matrix.add_apply, Matrix.add_apply, hs.apply i j]
    simp only [Matrix.single_apply, and_comm]
  exact (hUpdate low).splits_charpoly.mul (hUpdate high).splits_charpoly

end

#print axioms paired_factor_nodup
#print axioms paired_factor_disjoint
#print axioms paired_factor_splits

end Brockian.PentagonCyclicFactors
