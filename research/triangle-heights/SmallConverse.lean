module
public import FastCount
public import TriangleGeometry

@[expose] public section

/-!
# Finite sufficiency of Tunnell's test through 200

For every squarefree input in [1,200], the Lean kernel checks a triangle
certificate, or verifies failure of balance via the proven counting algorithm.
No general converse or analytic theorem is used.

The certificate lookup comes from small/small.csv. See small/build_small.py
for a search and the larger Euclid parameters from Mauro Fiorentini's table,
https://www.bitman.name/math/table/29. No external correctness is assumed.
-/

namespace RiemannLab
open Tunnell

private def lookup : ℕ → ℕ × ℕ × ℕ × ℕ
  | 5 => (9, 40, 41, 6)
  | 6 => (3, 4, 5, 1)
  | 7 => (175, 288, 337, 60)
  | 13 => (23400, 104329, 106921, 9690)
  | 14 => (16, 63, 65, 6)
  | 15 => (8, 15, 17, 2)
  | 21 => (7, 24, 25, 2)
  | 22 => (99, 4900, 4901, 105)
  | 23 => (279340175, 860959008, 905141617, 72306780)
  | 29 => (9801, 48029800, 48029801, 90090)
  | 30 => (5, 12, 13, 1)
  | 31 => (259200, 2553439, 2566561, 103320)
  | 34 => (17, 144, 145, 6)
  | 37 => (2744519400, 605164193929, 605170417321, 4737551070)
  | 38 => (722500, 1478979, 1646021, 118575)
  | 39 => (25, 312, 313, 10)
  | 41 => (369, 800, 881, 60)
  | 46 => (2783, 7056, 7585, 462)
  | 47 => (66669098675328, 206807355454175, 217287944875297, 12111037689240)
  | 53 => (2167115162604425289, 4339458828015711400, 4850493897329785961, 297855654284978790)
  | 55 => (11000, 13689, 17561, 1170)
  | 61 => (41319222568009, 247079532796200, 250510625883241, 9147755349330)
  | 62 => (1016754399, 1787598400, 2056525601, 121068780)
  | 65 => (65, 72, 97, 6)
  | 69 => (8303, 64896, 65425, 1976)
  | 70 => (28, 45, 53, 3)
  | 71 => (871200, 12945359, 12974641, 281820)
  | 77 => (39375, 15820288, 15820337, 63600)
  | 78 => (52, 675, 677, 15)
  | 79 => (687949225077919, 56429857458000000, 56434050774922081, 495683115837000)
  | 85 => (5929, 6120, 8521, 462)
  | 86 => (33124, 111843, 116645, 4641)
  | 87 => (6069128, 322389375, 322446497, 3353350)
  | 93 => (216600, 2079511, 2090761, 49210)
  | 94 => (14930496, 198868703, 199428385, 3974124)
  | 95 => (219640, 2082249, 2093801, 49062)
  | 101 => (355512032289477505000, 1983636403016747501961, 2015242462949760001961, 59085715926389725950)
  | 102 => (100, 2499, 2501, 35)
  | 103 => (20067393419819106676169083608175, 132621020196863562315713154320928, 134130664938047228374702001079697, 3594330884182957394223708580620)
  | 109 => (4313929, 9613800, 10537321, 436170)
  | 110 => (20, 99, 101, 3)
  | 111 => (888, 1225, 1513, 70)
  | 118 => (27647392252502500, 512729376742756899, 513474237010368101, 7750240619060775)
  | 119 => (7200, 20111, 21361, 780)
  | 127 => (737077523018416301657667425072979570175, 186922078080007964976015857504018246988288, 186923531308991520213350616180076637262337, 736495378234043911137389188146160344240)
  | 133 => (44872829575, 73641586392, 86236037017, 3524621430)
  | 134 => (59048028004, 4346532420003, 4346933487845, 30946159797)
  | 137 => (1896129, 21481600, 21565121, 385560)
  | 138 => (48, 575, 577, 10)
  | 141 => (96, 2303, 2305, 28)
  | 142 => (1613907572107424400, 24163111853494868639, 24216950098966011361, 370558339603112430)
  | 143 => (373956552, 10222644575, 10229482177, 115613670)
  | 145 => (441, 1160, 1241, 42)
  | 149 => (5463722889, 10549945000, 11880808361, 439806150)
  | 151 => (8258695200, 12087370159, 14639349841, 574934220)
  | 154 => (36, 77, 85, 3)
  | 157 => (147404045587456872091678693228041076315402559400, 169201022758527119195791148494627224037338539209, 224403517704336969924557513090674863160948472041, 8912332268928859588025535178967163570016480830)
  | 158 => (255672307359, 890456449600, 926434572641, 26841367980)
  | 159 => (758473352, 966119775, 1228278977, 48003410)
  | 161 => (207, 224, 305, 12)
  | 165 => (135, 352, 377, 12)
  | 166 => (29844404179628643, 37956281095343524, 48284238996030245, 1847158836039099)
  | 167 => (794500153071515378208, 13264275547700603190575, 13288048626437171422417, 177629677291221514380)
  | 173 => (175072567556953780393572422168134083759369, 11388207340680885712767338891498933966583400, 11389552969201600543101928087171460571651881, 75909946247628040203029119534348866602010)
  | 174 => (108, 725, 733, 15)
  | 181 => (7509450514593105000, 7956534775759786441, 10940671490772286441, 406267215244957950)
  | 182 => (12348, 117325, 117973, 1995)
  | 183 => (16293141516600, 318540716548681, 318957135928681, 3765688121910)
  | 190 => (19, 180, 181, 3)
  | 191 => (15612022246734581392193576107376159, 311605968616892651733376522100227200, 311996818759910472998178689881743841, 3568623927917636168751328944250920)
  | 194 => (4225, 13968, 14593, 390)
  | 197 => (413717117409693469499236618600, 3954573136447679135121631104969, 3976155246560604347409241506281, 64439689636898922846150369810)
  | 199 => (7627020108052236156064800, 194079924098630302529567599, 194229730921552615921952401, 1928529189133642599684180)
  | _ => (0, 0, 0, 0)

private def triangleOK (n : ℕ) : Bool :=
  let (a,b,c,d) := lookup n
  decide (0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ a^2 + b^2 = c^2 ∧ a*b = 2*n*d^2)

private theorem triangleOK_area {n : ℕ} (h : triangleOK n = true) : HasArea n := by
  unfold triangleOK at h
  obtain ⟨a,b,c,d,hw⟩ : ∃ a b c d, lookup n = (a,b,c,d) := by
    obtain ⟨a,b,c,d⟩ := lookup n
    exact ⟨a,b,c,d,rfl⟩
  rw [hw] at h
  have hv : 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ a^2 + b^2 = c^2 ∧ a*b = 2*n*d^2 :=
    of_decide_eq_true h
  obtain ⟨ha,hb,hc,hd,hr,hs⟩ := hv
  exact of_certificate n a b c d ha hb hc hd hr hs

/-- A one-sided sieve. Only necessity for a squarefree input is needed. -/
private def keep (n : ℕ) : Bool :=
  decide (0 < n ∧ n % 4 ≠ 0 ∧ n % 9 ≠ 0 ∧ n % 25 ≠ 0 ∧
    n % 49 ≠ 0 ∧ n % 121 ≠ 0 ∧ n % 169 ≠ 0)

private theorem keep_squarefree {n : ℕ} (hn : 0 < n) (h : Squarefree n) :
    keep n = true := by
  have hd (p : ℕ) (hp : p ≠ 1) : n % (p*p) ≠ 0 :=
    fun he => hp (Nat.isUnit_iff.mp (h p (Nat.dvd_of_mod_eq_zero he)))
  exact decide_eq_true ⟨hn, hd 2 (by decide), hd 3 (by decide), hd 5 (by decide),
    hd 7 (by decide), hd 11 (by decide), hd 13 (by decide)⟩

private def matchesCount (n : ℕ) : Bool :=
  if n % 2 = 0 then decide (fastCount 4 8 (n / 2) = 2 * fastCount 4 32 (n / 2))
  else decide (fastCount 2 8 n = 2 * fastCount 2 32 n)

private theorem count_of_balance {n : ℕ} (h : Tunnell.balanced n) :
    matchesCount n = true := by
  unfold Tunnell.balanced at h
  unfold matchesCount
  split
  · rw [ite_eq_left (by omega)] at h
    apply decide_eq_true
    rw [fastCount_eq 4 8 _ (by decide) (by decide),
        fastCount_eq 4 32 _ (by decide) (by decide), Int.natCast_ediv]
    exact h
  · rw [ite_eq_right (by omega)] at h
    apply decide_eq_true
    rw [fastCount_eq 2 8 _ (by decide) (by decide),
        fastCount_eq 2 32 _ (by decide) (by decide)]
    exact h

private def rowOK (n : ℕ) : Bool :=
  !keep n || triangleOK n || !matchesCount n

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem checked : (List.range 201).all rowOK = true := by
  decide +kernel

/-- Every positive squarefree input through 200 passing Tunnell's test
is the area of a rational right triangle. -/
theorem small_converse (n : ℕ) (hn : 0 < n) (hmax : n ≤ 200)
    (hs : Squarefree n) (hb : Tunnell.balanced n) : HasArea n := by
  have h := List.all_eq_true.mp checked n (List.mem_range.mpr (by omega))
  simp only [rowOK, keep_squarefree hn hs, count_of_balance hb, Bool.not_true,
    Bool.false_or, Bool.or_false] at h
  exact triangleOK_area h

end RiemannLab

#print axioms RiemannLab.small_converse
