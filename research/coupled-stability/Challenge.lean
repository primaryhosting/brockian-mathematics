module
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FinCases

@[expose] public section

/-!
# Spectral stability for coupled systems

The symmetric comparison matrix has diagonal a,c and off-diagonal −b.
Every uncertainty radius is absolute, entrywise and symmetric. The forcing
vector is held fixed. Paper applications take the displayed comparison
bounds in arXiv:2612.30255v1 (5.25) as inputs.
-/

namespace Coupled

noncomputable def quad (a b c x y : ℝ) : ℝ := a*x^2 - 2*b*x*y + c*y^2

noncomputable def det (a b c : ℝ) : ℝ := a*c - b^2

noncomputable def least (a b c : ℝ) : ℝ :=
  (a + c - Real.sqrt ((a-c)^2 + 4*b^2))/2

def box (a b c d u v w : ℝ) : Prop :=
  |u-a| ≤ d ∧ |v-b| ≤ d ∧ |w-c| ≤ d

def safe (a b c s d : ℝ) : Prop :=
  ∀ u v w : ℝ, box a b c d u v w →
    ∀ x y : ℝ, s*(x^2+y^2) ≤ quad u v w x y

noncomputable def dx (a b c j k : ℝ) : ℝ := (c*j+b*k)/det a b c
noncomputable def dy (a b c j k : ℝ) : ℝ := (b*j+a*k)/det a b c

noncomputable def gain (a b c j k x y : ℝ) : ℝ := j*x+k*y-quad a b c x y / 2

noncomputable def budget (a b c j k : ℝ) : ℝ :=
  (c*j^2+2*b*j*k+a*k^2)/(2*det a b c)

def limits (a b c j k p q h d : ℝ) : Prop :=
  ∀ u v w : ℝ, box a b c d u v w →
    (∀ x y : ℝ, 0 ≤ x → 0 ≤ y → u*x-v*y ≤ j → w*y-v*x ≤ k → x < p ∧ y < q) ∧
    ∀ x y : ℝ, gain u v w j k x y < h

/-- Squared norm and real dot product in finite coordinates. -/
noncomputable def dot {ι : Type} [Fintype ι] (x y : ι → ℝ) : ℝ := ∑ i, x i * y i

noncomputable def applyBlock {ι κ : Type} [Fintype ι] (M : κ → ι → ℝ)
    (x : ι → ℝ) : κ → ℝ := fun i => ∑ j, M i j * x j

/-- The unweighted five-cycle gap. -/
noncomputable def pentagonGap : ℝ := (5 - Real.sqrt 5) / 2

/-- Squared Euclidean norm of a five-vector. -/
noncomputable def pentagonMass (x : Fin 5 → ℝ) : ℝ := ∑ i, (x i)^2

/-- The weight at i belongs to the edge from i to i+1, with cyclic indexing. -/
noncomputable def pentagonEnergy (w x : Fin 5 → ℝ) : ℝ :=
  ∑ i, w i * (x i - x (i+1))^2

/-- The least Rayleigh value comes with a nonzero eigenvector. -/
theorem least_mode (a b c : ℝ) (hb : 0 < b) :
    let s := least a b c
    (∀ x y, s*(x^2+y^2) ≤ quad a b c x y) ∧
    ∃ x y : ℝ, 0 < x^2+y^2 ∧ a*x-b*y = s*x ∧ c*y-b*x = s*y ∧
      quad a b c x y = s*(x^2+y^2) := by
  sorry

/-- Sharp entrywise robustness of a prescribed spectral floor. The witness
(c−s+b, a−s+b) works even beyond the first singular perturbation. -/
theorem entrywise_radius (a b c s d : ℝ) (ha : s < a) (hc : s < c)
    (hb : 0 ≤ b) (hd : 0 ≤ d) :
    safe a b c s d ↔ d * (a+c-2*s+2*b) ≤ (a-s)*(c-s)-b^2 := by
  sorry

/-- Order-preserving inversion of the two comparison inequalities. -/
theorem displacement (a b c j k x y : ℝ) (ha : 0 < a) (hb : 0 ≤ b) (hc : 0 < c)
    (hd : 0 < det a b c) (hx : a*x-b*y ≤ j) (hy : c*y-b*x ≤ k) :
    x ≤ dx a b c j k ∧ y ≤ dy a b c j k := by
  sorry

/-- Completing the square, with the exact maximizing vector. -/
theorem energy (a b c j k : ℝ) (ha : 0 < a) (hd : 0 < det a b c) :
    (∀ x y, gain a b c j k x y ≤ budget a b c j k) ∧
    gain a b c j k (dx a b c j k) (dy a b c j k) = budget a b c j k := by
  sorry

/-- All three strict guarantees throughout the box are equivalent to five
affine tests on d. No smallness assumption on d or a priori definiteness
of the perturbed matrix is necessary. -/
theorem five_tests (a b c j k p q h d : ℝ) (hb : 0 ≤ b) (hj : 0 ≤ j) (hk : 0 ≤ k)
    (hp : 0 < p) (hq : 0 < q) (hr : 0 ≤ d) :
    let D := det a b c - d*(a+c+2*b)
    limits a b c j k p q h d ↔
      0 < a-d ∧ 0 < D ∧ c*j+b*k+d*(k-j) < p*D ∧
      b*j+a*k+d*(j-k) < q*D ∧
      c*j^2+2*b*j*k+a*k^2-d*(j-k)^2 < 2*h*D := by
  sorry

/-- Eliminate a negative block P, allowing an imperfect solve. A residual r
costs at most its squared norm divided by the curvature bound m. -/
theorem elimination {ι κ : Type} [Fintype ι] [Fintype κ]
    (A : ι → ι → ℝ) (B : κ → ι → ℝ) (P : κ → κ → ℝ)
    (s m : ℝ) (hm : 0 < m)
    (ha : ∀ x, s*dot x x ≤ dot x (applyBlock A x))
    (hp : ∀ z, dot z (applyBlock P z) ≤ -m*dot z z)
    (x : ι → ℝ) (z r : κ → ℝ)
    (hr : ∀ i, r i = applyBlock B x i + applyBlock P z i) :
    s*dot x x - dot r r / m ≤
      dot x (applyBlock A x) + 2*dot z (applyBlock B x) + dot z (applyBlock P z) := by
  sorry

/-- With the constraint solved exactly, negative semidefiniteness suffices.
This finite-dimensional identity underlies the sign in (5.28). -/
theorem exact_elimination {ι κ : Type} [Fintype ι] [Fintype κ]
    (A : ι → ι → ℝ) (B : κ → ι → ℝ) (P : κ → κ → ℝ)
    (hp : ∀ z, dot z (applyBlock P z) ≤ 0) (x : ι → ℝ) (z : κ → ℝ)
    (hz : ∀ i, applyBlock B x i + applyBlock P z i = 0) :
    dot x (applyBlock A x) ≤
      dot x (applyBlock A x) + 2*dot z (applyBlock B x) + dot z (applyBlock P z) := by
  sorry

/-- A spectral bracket for the comparison matrix of (5.25). -/
theorem paper_spectrum :
    det (979/1000) (52/1000) (315/1000) = 305681/1000000 ∧
    310952/1000000 < least (979/1000) (52/1000) (315/1000) ∧
    least (979/1000) (52/1000) (315/1000) < 310953/1000000 := by
  sorry

/-- The rational response values and optimized quadratic energy in (5.27)
and (5.29), using the displayed matrix and force bounds as exact inputs. -/
theorem paper_values :
    dx (979/1000) (52/1000) (315/1000) (41/100000000) (236/10000000) =
      27127/6113620000 ∧
    dy (979/1000) (52/1000) (315/1000) (41/100000000) (236/10000000) =
      578143/7642025000 ∧
    budget (979/1000) (52/1000) (315/1000) (41/100000000) (236/10000000) =
      1092646191/1222724000000000000 := by
  sorry

/-- The exact simultaneous entrywise tolerance for retaining a floor of 0.31.
At equality one shifted comparison matrix is singular. -/
theorem paper_floor_radius (d : ℝ) (hr : 0 ≤ d) :
    safe (979/1000) (52/1000) (315/1000) (31/100) d ↔ d ≤ 641/778000 := by
  sorry

/-- Exact simultaneous tolerance for the three strict inequalities.
The force bounds are held fixed while the three matrix entries vary. -/
theorem paper_joint_radius (d : ℝ) (hr : 0 ≤ d) :
    limits (979/1000) (52/1000) (315/1000) (41/100000000) (236/10000000)
      (444/100000000) (757/10000000) (894/1000000000000) d ↔ d < 21841/734928000 := by
  sorry

/-- The unperturbed comparison inequalities with the paper's strict bounds. -/
theorem paper_bounds :
    (∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
      (979/1000)*x - (52/1000)*y ≤ 41/100000000 →
      (315/1000)*y - (52/1000)*x ≤ 236/10000000 →
      x < 444/100000000 ∧ y < 757/10000000) ∧
    (∀ x y : ℝ, gain (979/1000) (52/1000) (315/1000) (41/100000000)
      (236/10000000) x y < 894/1000000000000) := by
  sorry

/-- Coupled five-cycles on the two mean-zero subspaces. The interaction
can be any function satisfying the indicated bound on its magnitude. -/
theorem coupled_pentagons (w z : Fin 5 → ℝ) (u v b s : ℝ)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : ∀ i, u ≤ w i) (hz : ∀ i, v ≤ z i)
    (F : (Fin 5 → ℝ) → (Fin 5 → ℝ) → ℝ)
    (hF : ∀ x y, |F x y| ≤ b * Real.sqrt (pentagonMass x) * Real.sqrt (pentagonMass y))
    (ha : 0 < u * pentagonGap - s)
    (hd : 0 ≤ (u * pentagonGap - s) * (v * pentagonGap - s) - b^2)
    (x y : Fin 5 → ℝ) (hx : (∑ i, x i) = 0) (hy : (∑ i, y i) = 0) :
    s * (pentagonMass x + pentagonMass y) ≤
      pentagonEnergy w x + pentagonEnergy z y - 2 * F x y := by
  sorry

/-- For unit weights and the cross term -2 b ⟨x,y⟩, the optimal bound is
the unit pentagon gap minus b. Parallel copies of one mode attain it. -/
theorem coupled_unit_sharp (b : ℝ) (hb : 0 ≤ b) :
    (∀ x y : Fin 5 → ℝ, (∑ i, x i) = 0 → (∑ i, y i) = 0 →
      (pentagonGap-b) * (pentagonMass x + pentagonMass y) ≤
        pentagonEnergy (fun _ => 1) x + pentagonEnergy (fun _ => 1) y -
          2*b * (∑ i, x i * y i)) ∧
    ∃ x : Fin 5 → ℝ, (∑ i, x i) = 0 ∧ 0 < pentagonMass x ∧
      (∀ i, 2*x i - x (i+1) - x (i+4) - b*x i = (pentagonGap-b)*x i) ∧
      (pentagonGap-b) * (pentagonMass x + pentagonMass x) =
        pentagonEnergy (fun _ => 1) x + pentagonEnergy (fun _ => 1) x -
          2*b * (∑ i, x i * x i) := by
  sorry

/-- A sharp lower bound for all pairs of five-cycles with prescribed edge
floors. Constant weights at both floors attain the bound simultaneously. -/
theorem weighted_optimal (u v b : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) (hb : 0 < b) :
    let s := least (u * pentagonGap) b (v * pentagonGap)
    (∀ w z : Fin 5 → ℝ, (∀ i, u ≤ w i) → (∀ i, v ≤ z i) →
      ∀ x y : Fin 5 → ℝ, (∑ i, x i) = 0 → (∑ i, y i) = 0 →
        s * (pentagonMass x + pentagonMass y) ≤
          pentagonEnergy w x + pentagonEnergy z y - 2*b * (∑ i, x i * y i)) ∧
    ∃ x y : Fin 5 → ℝ, (∑ i, x i) = 0 ∧ (∑ i, y i) = 0 ∧
      0 < pentagonMass x + pentagonMass y ∧
      s * (pentagonMass x + pentagonMass y) =
        pentagonEnergy (fun _ => u) x + pentagonEnergy (fun _ => v) y -
          2*b * (∑ i, x i * y i) := by
  sorry

end Coupled
