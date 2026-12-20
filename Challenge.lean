module
public import Mathlib
@[expose] public section
/-!
# RL-TGFQ-01 • Ordered Frobenius tuples and polynomial von Mangoldt weights
Riemann Lab, 20 December 2026. Arithmetic portion of Lichtman's comparison,
https://hexagonmath.org/2612.01398v1, pp. 2–3. Positive tuple length is n+1.
The argument includes repeated coordinates. No cohomological trace formula,
asymptotic error estimate or twin-prime conclusion is assumed or proved here.
-/
namespace RiemannLab
open Polynomial Module MulAction

variable (K : Type*) [Field K] [Fintype K] {L : Type*} [Field L] [Algebra K L] [Finite L]

/-- The n automorphisms of a finite field extension repeat every conjugate
as many times as the size of the stabilizer. -/
theorem frobenius_orbit_product (x : L) :
    (∏ i : Fin (finrank K L), (X - C (((fun y : L => y ^ Fintype.card K)^[i.val]) x))) =
      (minpoly K x).map (algebraMap K L) ^ (finrank K L / (minpoly K x).natDegree) := by
  sorry

end RiemannLab

namespace RiemannLab

section
variable (K : Type*) [Field K]

/-- Degree-normalized polynomial von Mangoldt weight, including the repeated
prime-power cases. Defined over the base field, independently of L. -/
noncomputable def seedLambda (F : Polynomial K) : ℕ := by
  classical
  exact if h : ∃ (P : Polynomial K) (a : ℕ), P.Monic ∧ Irreducible P ∧
      0 < a ∧ F = P ^ a then (Classical.choose h).natDegree else 0

theorem seedLambda_power (P : Polynomial K) (a : ℕ)
    (hP : P.Monic) (hi : Irreducible P) (ha : 0 < a) :
    seedLambda K (P ^ a) = P.natDegree := by
  sorry

theorem seedLambda_other (F : Polynomial K)
    (hF : ¬ ∃ (P : Polynomial K) (a : ℕ), P.Monic ∧ Irreducible P ∧ 0 < a ∧ F = P ^ a) :
    seedLambda K F = 0 := by
  sorry

end

/-- The number of seeds of a prescribed orbit polynomial is exactly its
polynomial von Mangoldt weight. -/
theorem minpolyPowerFiber_card (K L : Type*) [Field K] [Fintype K]
    [Field L] [Fintype L] [Algebra K L] {m : ℕ} (hm : Module.finrank K L = m)
    (F : Polynomial K) (hdeg : F.natDegree = m) :
    Nat.card {x : L // minpoly K x ^ (m / (minpoly K x).natDegree) = F} =
      seedLambda K F := by
  sorry

end RiemannLab

namespace RiemannLab
open Polynomial

noncomputable def monicList (K : Type*) [Field K] [Fintype K] (n : ℕ) : Finset (Polynomial K) := by
  classical
  letI : Fintype {F : Polynomial K // F.Monic ∧ F.natDegree = n} :=
    Fintype.ofEquiv (Fin n → K) ((Polynomial.monicEquivDegreeLT (R := K) n).trans (Polynomial.degreeLTEquiv K n).toEquiv).symm
  exact Finset.univ.image (fun F : {F : Polynomial K // F.Monic ∧ F.natDegree = n} => F.val)

theorem mem_monicList (K : Type*) [Field K] [Fintype K] (n : ℕ) (F : Polynomial K) :
    F ∈ monicList K n ↔ F.Monic ∧ F.natDegree = n := by
  sorry

/-- Exact mass of the polynomial von Mangoldt weight on monics of positive degree. -/
theorem sum_seedLambda (K : Type*) [Field K] [Fintype K] (m : ℕ) (hm : 0 < m) :
    ∑ F ∈ monicList K m, seedLambda K F = Fintype.card K ^ m := by
  sorry

end RiemannLab

namespace RiemannLab

/-- Moving slot i to slot i+1 is a single cycle, also for the singleton. -/
theorem right_rotation_cycle (n : ℕ) :
    (finRotate (n+1)).IsCycleOn Set.univ := by
  sorry

variable (K : Type*) [Field K] [Fintype K] {Ω : Type*} [Field Ω] [Algebra K Ω]

/-- Apply the Q-power Frobenius and move each entry one position to the right.
The value at the new index i is taken from its predecessor. -/
def twistedFrobenius (n : ℕ) (v : Fin (n+1) → Ω) : Fin (n+1) → Ω :=
  fun i => FiniteField.frobeniusAlgHom K Ω (v ((finRotate (n+1)).symm i))

end RiemannLab

namespace RiemannLab
open Polynomial UniqueFactorizationMonoid

section
variable (K : Type*) [Field K]

/-- Distinct monic irreducible divisors, each counted once. -/
noncomputable def distinctPrimes (F : Polynomial K) : Finset (Polynomial K) := by
  classical
  exact (normalizedFactors F).toFinset

theorem mem_distinctPrimes (F P : Polynomial K) (hF : F ≠ 0) :
    P ∈ distinctPrimes K F ↔ P.Monic ∧ Irreducible P ∧ P ∣ F := by
  sorry

/-- The derivative at one of the finite Euler product is minus the
degree-normalized von Mangoldt weight, including the constant monic. -/
theorem eval_derivative_distinctPrimes (F : Polynomial K) (hF : F.Monic) :
    eval (1 : ℂ) (derivative (∏ P ∈ distinctPrimes K F,
      (1 - (X : ℂ[X]) ^ P.natDegree))) = -(seedLambda K F : ℂ) := by
  sorry

end

end RiemannLab

namespace RiemannLab
open Polynomial
section
variable (K : Type*) [Field K] [Fintype K]

/-- All monic polynomials in a residue class, with no coprimality restriction. -/
noncomputable def residueMonics (m : ℕ) (g a : K[X]) : Finset K[X] := by
  classical
  exact (monicList K m).filter (fun F => g ∣ F - a)

theorem mem_residueMonics (m : ℕ) (g a F : K[X]) :
    F ∈ residueMonics K m g a ↔ (F.Monic ∧ F.natDegree = m) ∧ g ∣ F - a := by
  sorry

variable (Ω : Type*) [Field Ω] [Algebra K Ω]

abbrev GeometricFixedFiber (n : ℕ) (F : K[X]) :=
  {v : Fin (n+1) → Ω // twistedFrobenius K n v = v ∧
    (∏ i, (X - C (v i))) = F.map (algebraMap K Ω)}

abbrev ResidueFixedPoints (n : ℕ) (g a : K[X]) :=
  Σ F : ↥(residueMonics K (n+1) g a), GeometricFixedFiber K Ω n F.val

variable [IsAlgClosed Ω]

theorem geometricFixedFiber_card {n : ℕ} (F : K[X]) (hd : F.natDegree = n+1) :
    Finite (GeometricFixedFiber K Ω n F) ∧
    Nat.card (GeometricFixedFiber K Ω n F) = seedLambda K F := by
  sorry

/-- Arithmetic point count for every residue, including nonunits. -/
theorem residueFixedPoints_card (n : ℕ) (g a : K[X]) :
    Finite (ResidueFixedPoints K Ω n g a) ∧
    Nat.card (ResidueFixedPoints K Ω n g a) =
      ∑ F ∈ residueMonics K (n+1) g a, seedLambda K F := by
  sorry

/-- Differentiating the finite sum of Euler products recovers the same count. -/
theorem residueFixedPoints_derivative (n : ℕ) (g a : K[X]) :
    eval (1 : ℂ) (derivative (∑ F ∈ residueMonics K (n+1) g a,
      ∏ P ∈ distinctPrimes K F, (1 - (X : ℂ[X]) ^ P.natDegree))) =
    -(Nat.card (ResidueFixedPoints K Ω n g a) : ℂ) := by
  sorry

end

end RiemannLab
