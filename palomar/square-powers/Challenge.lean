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

def images (K : Mat ι) : Set (Mat ι) :=
  {Y | ∃ A B C D : Small ι, Y = act A B C D K}

/-- The crossed pair of edges, using the same row and column grouping as W. -/
def swapMat (ι : Type) [DecidableEq ι] : Mat ι :=
  Matrix.of fun i j => if i.swap = j then 1 else 0

/-- The product of a pair in the row and a pair in the column. -/
def bell (ι : Type) [DecidableEq ι] : Mat ι :=
  Matrix.of fun i j => if i.1 = i.2 ∧ j.1 = j.2 then 1 else 0

/-- Eto's unflipped W on any finite alphabet. -/
def edgeSum (ι : Type) [DecidableEq ι] : Mat ι := swapMat ι + bell ι

def ratio (q : ℕ) : ℝ := ((q : ℝ)^2 + q - 1) / (q : ℝ)^2

theorem binary_copies (n : ℕ) (hn : 0 < n)
    (d : Words (Fin 2) n × Words (Fin 2) n → ℂ) (hd : ∀ i, d i ≠ 0) :
    diagonal d ∉ closure (images (grouped n W)) := by
  sorry

theorem edge_copies (ι : Type) [Fintype ι] [DecidableEq ι] (hq : 2 ≤ Fintype.card ι)
    (n : ℕ) (hn : 0 < n) (d : Words ι n × Words ι n → ℂ) (hd : ∀ i, d i ≠ 0) :
    diagonal d ∉ closure (images (grouped n (edgeSum ι))) := by
  sorry

open scoped Matrix.Norms.L2Operator

theorem quantitative (K : Mat ι) (hK : IsUnit K.det) (hq : 0 < Fintype.card ι)
    (r : ℝ) (hr : 0 ≤ r) (hs : r^2 * (Fintype.card ι : ℝ)^4 ≤ ‖score K‖)
    (n : ℕ) (Y : Mat (Words ι n)) (hy : Y ∈ images (grouped n K)) :
    (r^n - 1) / (r^n + 1) ≤ ‖Y - 1‖ := by
  sorry

theorem edge_gap (ι : Type) [Fintype ι] [DecidableEq ι] (hq : 2 ≤ Fintype.card ι)
    (n : ℕ) (Y : Mat (Words ι n)) (hy : Y ∈ images (grouped n (edgeSum ι))) :
    ((ratio (Fintype.card ι))^n - 1) / ((ratio (Fintype.card ι))^n + 1) ≤ ‖Y - 1‖ := by
  sorry

theorem binary_gap (n : ℕ) (Y : Mat (Words (Fin 2) n)) (hy : Y ∈ images (grouped n W)) :
    (((5:ℝ)/4)^n - 1) / (((5:ℝ)/4)^n + 1) ≤ ‖Y - 1‖ := by
  sorry

/-- The two binary alphabets encode signed differences, computed in the integers. -/
def diff {n : ℕ} (a b : Words (Fin 2) n) : Fin n → ℤ :=
  fun i => (a i).val - (b i).val

section
variable {n : ℕ} {α β : Type} [DecidableEq α] [DecidableEq β]

/-- Take exactly the rows and columns indexed by two lists of words. -/
def selectWords (a : α → Words (Fin 2) n) (b : β → Words (Fin 2) n) :
    Matrix (α × β) (α × β) ℂ :=
  (grouped n W).submatrix (fun p => (a p.1, b p.2)) (fun p => (a p.1, b p.2))

theorem code_iff (a : α → Words (Fin 2) n) (b : β → Words (Fin 2) n) :
    selectWords a b = 1 ↔ Function.Injective (fun p : α × β => diff (a p.1) (b p.2)) := by
  sorry

end

def leftCode : Fin 3 → Words (Fin 2) 2 := ![![0,0], ![0,1], ![1,0]]
def rightCode : Fin 2 → Words (Fin 2) 2 := ![![0,0], ![1,1]]

theorem six_labels : selectWords leftCode rightCode = 1 := by
  sorry

end
end SquarePower
