module
public import TunnellSplit
public import Mathlib.Data.Int.Sqrt
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

@[expose] public section

/-!
# A bounded two-coordinate algorithm for ternary representation numbers

The evaluator visits the signed y and z intervals, never materializing
a set of triples. For each pair a single integer square root test counts
the admissible x coordinates. The correctness theorem includes n = 0.
-/
namespace Tunnell

/-- Possible signed coordinates when their term has coefficient k. -/
def coords (k n : ℕ) : Finset ℤ :=
  let r : ℤ := (n / k).sqrt
  Finset.Icc (-r) r

/-- Number of signed square roots of d. In particular zero has one. -/
def rootCount (d : ℤ) : ℕ :=
  let r := Int.sqrt d
  if r ^ 2 = d then (if r = 0 then 1 else 2) else 0

/-- Count the solutions of x² + b y² + c z² = n using bounded signed
coordinate pairs and exact integer square roots. -/
def fastCount (b c n : ℕ) : ℕ :=
  ∑ y ∈ coords b n, ∑ z ∈ coords c n, rootCount ((n : ℤ) - b * y ^ 2 - c * z ^ 2)

private def roots (d : ℤ) : Finset ℤ :=
  let r := Int.sqrt d
  if r ^ 2 = d then {r, -r} else ∅

private theorem mem_roots {d x : ℤ} : x ∈ roots d ↔ x ^ 2 = d := by
  unfold roots
  dsimp only
  split
  next h =>
    rw [Finset.mem_insert, Finset.mem_singleton, ← sq_eq_sq_iff_eq_or_eq_neg, h]
  next h =>
    simp only [Finset.notMem_empty, false_iff]
    intro he
    apply h
    rw [← he, sq x, sq, Int.sqrt_eq, ← Int.natCast_mul, Int.natAbs_mul_self]

private theorem rootCount_eq (d : ℤ) : rootCount d = (roots d).card := by
  unfold rootCount roots
  dsimp only
  split
  · split
    next h => simp [h]
    next h => exact (Finset.card_pair (by omega : Int.sqrt d ≠ -Int.sqrt d)).symm
  · exact Finset.card_empty.symm

private theorem mem_coords {k n : ℕ} {v : ℤ} (hk : 0 < k)
    (h : (k : ℤ) * v ^ 2 ≤ n) : v ∈ coords k n := by
  have hm : v.natAbs ^ 2 * k ≤ n := by
    rw [mul_comm]
    rw [← Int.natAbs_pow_two v] at h
    exact_mod_cast h
  have hs := Nat.le_sqrt'.mpr ((Nat.le_div_iff_mul_le hk).mpr hm)
  simp only [coords, Finset.mem_Icc]
  rcases Int.natAbs_eq v with hp | hp <;> omega

/-- The evaluator counts each signed ordered triple exactly once. -/
theorem fastCount_eq (b c n : ℕ) (hb : 0 < b) (hc : 0 < c) :
    fastCount b c n = R b c (n : ℤ) := by
  have hb' : (0 : ℤ) < b := by omega
  have hc' : (0 : ℤ) < c := by omega
  have hm : Set.MapsTo Prod.snd (↑(solutions b c n) : Set (ℤ × ℤ × ℤ))
      (↑(coords b n ×ˢ coords c n) : Set (ℤ × ℤ)) := by
    rintro ⟨x,y,z⟩ h
    have he := (mem_solutions hb' hc').mp h
    have hx := sq_nonneg x
    have hy := mul_nonneg hb'.le (sq_nonneg y)
    have hz := mul_nonneg hc'.le (sq_nonneg z)
    exact Finset.mem_product.mpr ⟨mem_coords (v := y) hb (by omega), mem_coords (v := z) hc (by omega)⟩
  unfold R fastCount
  rw [Finset.card_eq_sum_card_fiberwise hm, Finset.sum_product]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => ?_
  rw [rootCount_eq]
  refine Finset.card_bij (fun x _ => (x,y,z)) ?_ ?_ ?_
  · intro x h
    have he := mem_roots.mp h
    exact Finset.mem_filter.mpr ⟨(mem_solutions hb' hc').mpr (by omega),rfl⟩
  · intro x _ x' _ he
    exact congrArg Prod.fst he
  · rintro ⟨x,y',z'⟩ h
    obtain ⟨hm,he⟩ := Finset.mem_filter.mp h
    have hf := (mem_solutions hb' hc').mp hm
    change (y',z') = (y,z) at he
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    exact ⟨x,mem_roots.mpr (by omega),rfl⟩

/-- Exact size of the rectangle scanned by the evaluator. -/
theorem pairs_card (b c n : ℕ) :
    (coords b n ×ˢ coords c n).card =
      (2 * (n / b).sqrt + 1) * (2 * (n / c).sqrt + 1) := by
  simp only [Finset.card_product, coords, Int.card_Icc]
  congr 1 <;> omega

/-- Uniform bound on the number of candidate pairs, not the number of
individual bit operations. All four Tunnell forms satisfy the hypotheses. -/
theorem pairs_bound (b c n : ℕ) (hb : 2 ≤ b) (hc : 8 ≤ c) :
    (coords b n ×ˢ coords c n).card ≤ n + 4 * n.sqrt + 1 := by
  rw [pairs_card]
  have hu := Nat.sqrt_le_sqrt (Nat.div_le_self n b)
  have hv := Nat.sqrt_le_sqrt (Nat.div_le_self n c)
  have hx : (n / b).sqrt ^ 2 * 2 ≤ n := by
    exact (Nat.mul_le_mul_left _ hb).trans
      ((Nat.le_div_iff_mul_le (show 0 < b by omega)).mp (Nat.sqrt_le' _))
  have hy : (n / c).sqrt ^ 2 * 8 ≤ n := by
    exact (Nat.mul_le_mul_left _ hc).trans
      ((Nat.le_div_iff_mul_le (show 0 < c by omega)).mp (Nat.sqrt_le' _))
  have hxy : 4 * (n / b).sqrt * (n / c).sqrt ≤ n := by
    have H : 4 * (n / b).sqrt * (n / c).sqrt ≤
        (n / b).sqrt ^ 2 + 4 * (n / c).sqrt ^ 2 := by
      exact_mod_cast (show 4 * ((n / b).sqrt : ℤ) * ((n / c).sqrt : ℤ) ≤
          ((n / b).sqrt : ℤ) ^ 2 + 4 * ((n / c).sqrt : ℤ) ^ 2 from by
        nlinarith only [sq_nonneg (((n / b).sqrt : ℤ) - 2 * ((n / c).sqrt : ℤ))])
    omega
  nlinarith only [hxy, hu, hv]

end Tunnell

#print axioms Tunnell.fastCount_eq
#print axioms Tunnell.pairs_card
#print axioms Tunnell.pairs_bound
