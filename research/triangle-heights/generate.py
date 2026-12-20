"""Regenerate Lean data and a checked theorem from the exact triangle CSV."""
from pathlib import Path
from csv import reader
with open('triangles.csv') as f:
    r=reader(f)
    assert next(r)==['s','a','b','c','d']
    rows=[tuple(map(int,v)) for v in r]
assert len(rows)==17217
assert [r[0] for r in rows]==sorted({r[0] for r in rows})
source="""module
public import TriangleGeometry

@[expose] public section

namespace RiemannLab

/- Each row is (area, first leg, second leg, hypotenuse, denominator).
All three lengths share the same positive denominator. -/
abbrev Entry := ℕ × ℕ × ℕ × ℕ × ℕ

def valid (w : Entry) : Bool :=
  let (n,a,b,c,d) := w
  decide (0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ a^2 + b^2 = c^2 ∧ a*b = 2*n*d^2)

theorem valid_area (w : Entry) (h : valid w = true) : HasArea w.1 := by
  obtain ⟨n,a,b,c,d⟩ := w
  have hv : 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ a^2 + b^2 = c^2 ∧ a*b = 2*n*d^2 :=
    of_decide_eq_true h
  obtain ⟨ha,hb,hc,hd,hr,hs⟩ := hv
  exact of_certificate n a b c d ha hb hc hd hr hs

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
"""
names=[]
for i in range(0,len(rows),100):
    n='batch'+str(i//100)
    names.append(n)
    source+='\ndef '+n+' : List Entry := [\n  '+',\n  '.join('('+','.join(map(str,w))+')' for w in rows[i:i+100])+']\n'
    source+='theorem '+n+'_ok : '+n+'.all valid = true := by decide +kernel\n'
source+='\ndef batches : List (List Entry) := ['+', '.join(names)+']\n\n'
source+='theorem all_checked : batches.all (fun b => b.all valid) = true := by\n'
source+='  simp only [batches, List.all_cons, List.all_nil,\n    '+',\n    '.join(', '.join(n+'_ok' for n in names[i:i+6]) for i in range(0,len(names),6))+', Bool.and_self]\n'
source+="""
/-- Every displayed row gives an actual rational right triangle. -/
theorem certified (w : Entry) (hw : w ∈ batches.flatten) : HasArea w.1 := by
  obtain ⟨b,hb,hw⟩ := List.mem_flatten.mp hw
  have h : b.all valid = true := List.all_eq_true.mp all_checked b hb
  exact valid_area w (List.all_eq_true.mp h w hw)

theorem certified_scaled (w : Entry) (hw : w ∈ batches.flatten) (k : ℕ) (hk : 0 < k) :
    HasArea (↑(k^2 * w.1 : ℕ)) := by
  rw [Nat.cast_mul, Nat.cast_pow]
  exact scale_area (by exact_mod_cast hk) (certified w hw)

end RiemannLab

#print axioms RiemannLab.certified
#print axioms RiemannLab.certified_scaled
"""
Path('CertifiedAreas.lean').write_text(source)
