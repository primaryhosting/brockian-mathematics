module
public import PentagonGeneralMultiplicities
public import PentagonMultiplicity
public import PentagonCyclicFactors

@[expose] public section

/-! ## Exact rooted spectral recovery for arbitrary real symmetric attachments -/

noncomputable section

open Matrix Polynomial
open Brockian.PentagonRootedProductMatrix
open RiemannLab.PentagonMultiplicity

namespace RiemannLab.PentagonGeneralRootedRecovery

/-- Equality of spectra of the pentagon rooted products determines the
characteristic polynomials of their real symmetric attachments and both
root principal minors. This includes roots invisible to some eigenspaces. -/
theorem exact_rooted_polynomials {m n : ℕ}
    (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (r : Fin (m + 1))
    (B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (s : Fin (n + 1))
    (hsA : A.IsSymm) (hsB : B.IsSymm)
    (h : (rootedProduct A pentagonLaplacian r).charpoly =
      (rootedProduct B pentagonLaplacian s).charpoly) :
    A.charpoly = B.charpoly ∧
      (A.submatrix r.succAbove r.succAbove).charpoly =
        (B.submatrix s.succAbove s.succAbove).charpoly := by
  classical
  have hroots : A.charpoly.roots = B.charpoly.roots := by
    apply Multiset.ext.mpr
    intro x
    simp only [Polynomial.count_roots]
    have ha := Brockian.PentagonGeneralMultiplicities.recover_unshifted_multiplicity A hsA r x
    have hb := Brockian.PentagonGeneralMultiplicities.recover_unshifted_multiplicity B hsB s x
    dsimp only at ha hb
    rw [h] at ha
    exact ha.symm.trans hb
  have hp : A.charpoly = B.charpoly := by
    have hAherm : A.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hsA
    have hBherm : B.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hsB
    rw [hAherm.splits_charpoly.eq_prod_roots_of_monic A.charpoly_monic,
      hBherm.splits_charpoly.eq_prod_roots_of_monic B.charpoly_monic, hroots]
  let Q₁ := (A.submatrix r.succAbove r.succAbove).charpoly
  let Q₂ := (B.submatrix s.succAbove s.succAbove).charpoly
  have hbA : (pairedFactor A.charpoly Q₁).Monic :=
    Brockian.PentagonCyclicFactors.paired_factor_monic A r
  have hbB : (pairedFactor A.charpoly Q₂).Monic := by
    rw [hp]
    exact Brockian.PentagonCyclicFactors.paired_factor_monic B s
  have hdegA : Q₁.natDegree < A.charpoly.natDegree := by simp [Q₁]
  have hdegB : Q₂.natDegree < A.charpoly.natDegree := by rw [hp]; simp [Q₂]
  have hpolys : A.charpoly * pairedFactor A.charpoly Q₁ ^ 2 =
      A.charpoly * pairedFactor A.charpoly Q₂ ^ 2 := by
    rw [charpoly_rootedPentagon, charpoly_rootedPentagon, ← hp] at h
    exact h
  exact ⟨hp, root_minor_eq_of_same_attachment_polynomial _ _ _ A.charpoly_monic
    hbA hbB hdegA hdegB hpolys⟩

end RiemannLab.PentagonGeneralRootedRecovery
