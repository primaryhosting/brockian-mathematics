module
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.GroupTheory.Index
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Data.ZMod.QuotientRing
public import Mathlib.Algebra.Group.Pi.Units
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Order
public import Mathlib.Algebra.Polynomial.RingDivision
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Data.Nat.Squarefree

@[expose] public section

/-!
# Exact eigenvalue multiplicities for twin-residue graphs

The operator is twice the identity minus adjacency on residues a for which
a and a + 2 are units, with edges at steps of three in either direction.
For positive multiples of 15, three explicit prime products give the
characteristic polynomial and every real algebraic multiplicity. Reducing
to the product of distinct prime factors explains the common scale factor.
-/

namespace Wheel
open scoped Classical

/-- A translate avoids every forbidden nonunit at the offsets in S. -/
def allowed (S : Finset ℕ) {n : ℕ} (a : ZMod n) : Prop :=
  ∀ s ∈ S, IsUnit (a + (s : ZMod n))

/-- Number of translates surviving the entire offset test. -/
noncomputable def survivors (n : ℕ) (S : Finset ℕ) : ℕ :=
  Nat.card {a : ZMod n // allowed S a}

/-- Number of distinct forbidden classes at a prime p. Negation preserves cardinality. -/
noncomputable def localLoss (p : ℕ) (S : Finset ℕ) : ℕ :=
  (S.image (fun (a : ℕ) => (a : ZMod p))).card

/-- Combine the prime counts with the number of lifts from the squarefree modulus. -/
noncomputable def formula (n : ℕ) (S : Finset ℕ) : ℕ :=
  (n / ∏ p ∈ n.primeFactors, p) * ∏ p ∈ n.primeFactors, (p - localLoss p S)

/-- Retain both entries of a difference-two pair as units. -/
def ok {M : ℕ} (a : ZMod M) : Prop := IsUnit a ∧ IsUnit (a+2)

/-- Surviving residues, with no quotient by path or translation. -/
abbrev Vertex (M : ℕ) := {a : ZMod M // ok a}

/-- A surviving residue whose predecessor at step three does not survive. -/
abbrev Start (M : ℕ) := {a : ZMod M // ok a ∧ ¬ok (a-3)}

/-- Size of the path at a start, using the four-vertex exclusion. -/
noncomputable def len {M : ℕ} (a : Start M) : ℕ :=
  if ok (a.val+3) then (if ok (a.val+6) then 3 else 2) else 1

/-- Number of starts with a given path size. -/
noncomputable def countLen (M k : ℕ) : ℕ :=
  Nat.card {a : Start M // len a = k}

/-- A path start together with a valid position in that path. -/
abbrev Site (M : ℕ) := Σ a : Start M, Fin (len a)

/-- The residue corresponding to a path position. -/
def pos {M : ℕ} (i : Site M) : ZMod M :=
  i.1.val + (i.2.val : ZMod M)*3

open Polynomial

/-- Adjacency on the retained residues. -/
noncomputable def adj (M : ℕ) [NeZero M] : Matrix (Vertex M) (Vertex M) ℝ :=
  Matrix.of fun i j => if j.val = i.val - 3 ∨ j.val = i.val + 3 then 1 else 0

/-- Keep the diagonal two, also at endpoints and isolated vertices. -/
noncomputable def H (M : ℕ) [NeZero M] : Matrix (Vertex M) (Vertex M) ℝ :=
  (2 : ℝ) • (1 : Matrix _ _ ℝ) - adj M

/-- Consecutive surviving windows of lengths one, two and three, as prime products. -/
noncomputable def V (M : ℕ) : ℕ := formula M {0,2}
noncomputable def E (M : ℕ) : ℕ := formula M {0,2,3,5}
noncomputable def T (M : ℕ) : ℕ := formula M {0,2,3,5,6,8}

/-- Number of copies of the central eigenvalue, including one per triple. -/
noncomputable def center (M : ℕ) : ℕ := V M + 2*T M - 2*E M
/-- Number of copies of each of 1 and 3. -/
noncomputable def paired (M : ℕ) : ℕ := E M - 2*T M

/-- Chinese remainder product for every finite offset set and every positive modulus. -/
theorem survivors_formula (n : ℕ) [NeZero n] (S : Finset ℕ) :
    survivors n S = formula n S := by
  sorry

/-- The oriented step-three graph is a disjoint union of the indicated paths. -/
theorem index_paths {M : ℕ} [NeZero M] (h15 : 15 ∣ M) :
    ∃ e : Site M ≃ Vertex M, (∀ i, (e i).val = pos i) ∧
      (∀ i j : Site M, pos j = pos i + 3 ↔ i.1 = j.1 ∧ j.2.val = i.2.val + 1) := by
  sorry

variable {M : ℕ} [NeZero M]

/-- Count the maximal paths directly from the prime divisors and their lifts. -/
theorem component_counts (h15 : 15 ∣ M) :
    countLen M 1 = V M + T M - 2*E M ∧
    countLen M 2 = paired M ∧ countLen M 3 = T M ∧
    countLen M 1 + countLen M 3 = center M := by
  sorry

/-- The characteristic polynomial of the restricted operator on the actual residues. -/
theorem characteristic (h15 : 15 ∣ M) :
    (H M).charpoly = (X - C 2)^(center M) * ((X - C 1)*(X - C 3))^(paired M) *
      (X^2 - C 4 * X + C 2)^(T M) := by
  sorry

/-- Algebraic multiplicity at any real point, including all absent values. -/
theorem multiplicity (h15 : 15 ∣ M) (x : ℝ) :
    (H M).charpoly.rootMultiplicity x =
      if x = 2 then center M else if x = 1 ∨ x = 3 then paired M
        else if x = 2 - Real.sqrt 2 ∨ x = 2 + Real.sqrt 2 then T M else 0 := by
  sorry

/-- The five multiplicities sum to the size of the actual vertex set. -/
theorem accounts_for_all (h15 : 15 ∣ M) :
    center M + 2 * paired M + 2 * T M = Nat.card (Vertex M) := by
  sorry

/-- Removing repeated prime factors gives the base characteristic polynomial. -/
theorem characteristic_lift (h15 : 15 ∣ M) (r : ℕ) [NeZero r]
    (hr : r = ∏ p ∈ M.primeFactors, p) :
    (H M).charpoly = (H r).charpoly ^ (M/r) := by
  sorry

/-- Every real root multiplicity scales by the same integer. -/
theorem multiplicity_lift (h15 : 15 ∣ M) (r : ℕ) [NeZero r]
    (hr : r = ∏ p ∈ M.primeFactors, p) (x : ℝ) :
    (H M).charpoly.rootMultiplicity x = (M/r) * (H r).charpoly.rootMultiplicity x := by
  sorry

/-- Reduction to the radical is projection from disjoint copies of the smaller graph.
The labels of the copies are chosen on path starts and extended along each path. -/
theorem graph_lift {M r : ℕ} [NeZero M] [NeZero r]
    (h15 : 15 ∣ M) (hr : r = ∏ p ∈ M.primeFactors, p) (hd : r ∣ M) :
    ∃ e : Vertex M ≃ Fin (M/r) × Vertex r,
      (∀ u, (e u).2.val = ZMod.castHom hd (ZMod r) u.val) ∧
      ∀ u v, v.val = u.val + 3 ↔
        (e u).1 = (e v).1 ∧ (e v).2.val = (e u).2.val + 3 := by
  sorry

end Wheel
