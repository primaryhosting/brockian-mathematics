# Tunnell counts and the least common denominator of a rational right triangle

Christopher Brock · Riemann Lab · 20 December 2026 · Lean 4.36.0

**Theorem.** Choose a positive integer K, any threshold N and any one of the residues 5, 6 or 7 modulo 8. There is a squarefree area s above N in the chosen class with a rational right triangle. Both Tunnell counts are zero, and the least possible common denominator of the three sides is above N and divisible by K. This is `minimum_divisible`. The proof uses Mathlib’s Dirichlet theorem and the elementary bound below. It needs no conjecture about elliptic curves.

**How much information about a triangle survives in the two counts?** A triangle of area 41 needs a common denominator at least ten times as large as one of area 65, even though the two areas have the same residue modulo 24 and identical, nonzero representation counts. We prove the two minima and a general lower bound from any prime factor of a squarefree area. The project separates the arithmetic test from the problem of constructing the sides.

| Squarefree area | Residue mod 24 | R₈ | R₃₂ | Triangle, all three numerators over one denominator | Least denominator |
| --- | ---: | ---: | ---: | --- | ---: |
| 41 | 17 | 32 | 16 | (369, 800, 881) / 60 | 60 |
| 65 | 17 | 32 | 16 | (65, 72, 97) / 6 | 6 |

[Statements](Challenge.lean) · [Proofs](Solution.lean) · [Origins and review](formalization.yaml)

## Definitions and scope

For a positive squarefree integer s, let (m,b) = (s,2) if s is odd and (s/2,4) otherwise. Let Rᵤ count ordered signed integer triples with x² + by² + uz² = m. Balance means R₈ = 2R₃₂. For a triangle with positive rational sides define its common denominator to be the least positive integer clearing all three sides. Write H(s,D) if some right triangle of area s has common denominator at most D. This height differs from the maximum numerator or denominator of the two legs used by [Goldberg](https://arxiv.org/abs/2106.07373).

### A bound with an attainable equality case

For any prime p dividing s, our theorem `prime_bound` gives

$$
H(s,D) \implies p^3-p \leq 4s D^2.
$$

Divide out the common factor g in the integer triangle numerators. Euclid's classification gives parameters u > v > 0 and primitive area A = uv(u−v)(u+v). Since g²A = sd² with s squarefree, g divides d. Thus A = sr² for some r ≤ D. A prime dividing s must divide one of the four factors, so p ≤ w = u+v. Put t = u−v. Then 4A = wt(w²−t²). The inequality t(w²−t²) ≥ w²−1 follows by factoring the difference as (t−1)(w²−t²−t−1). The latter factors are nonnegative because 1 ≤ t < w. Monotonicity of w³−w gives the bound.

For positive D and odd p, equality gives the explicit triangle with numerators p, (p²−1)/2 and (p²+1)/2 over D. The same bound rules out every smaller denominator. This is `equality_threshold`. For s = 34 and p = 17, D = 6 attains equality. In particular, for s = 2p with odd p, `twice_prime_bound` gives 8D² ≥ p²−1.

### Constructing arbitrarily large minima with prescribed divisibility

Let M = K(N+1). Choose c in {5,6,7}. By Dirichlet’s theorem there is a prime p = 1 + 2(4M)²(c+8t) with t a nonnegative integer. The initial term is odd and is 1 modulo (4M)², so it is coprime to the step 16(4M)².

Write u = c+8t, x = (4M)²u and u(1+x) = b²j with j squarefree. Both u and 1+x are smaller than p, so p does not divide j. Set s = pj and D = 4Mb. Then s is squarefree and

$$
p^3-p = 4px(1+x) = 4sD^2.
$$

The equality theorem gives a triangle and proves that D is its area's minimum over all triangles. Both s and D exceed N, and K divides D. Since x is divisible by 8, b²j is c modulo 8. In these three classes 4 cannot divide b²j, hence b is odd and b² is 1 modulo 8. Consequently s is c modulo 8, so the two counts vanish by elementary square residues. The construction works separately in each class. Divisibility is prescribed, while the exact minimum depends on the constructed prime.

For example, take M = 1, c = 6 and t = 0. Then p = 193, u(1+x) = 582 and s = 112326. The least common denominator is 4. The triangle is (193, 18624, 18625) / 4.

### What balance cannot tell us

- For 41 and 65, the kernel checks exact counts and excludes every smaller common denominator by a finite search. This proves `same_counts_different_heights` and `no_height_predictor`. No function of the residue modulo 24 and the two counts alone can always recover the least denominator, even on realized odd squarefree inputs with positive balanced counts. An algorithm with the full input s is outside this restriction.
- For every D there is a prime p > 3D, p ≡ 3 mod 4, for which s = 2p is squarefree, both counts vanish, and H(s,D) fails. We prove `beyond_every_cutoff` by taking a prime factor congruent to 3 mod 4 of 4(3D)!−1 and using the bound above. This statement by itself makes no existence claim for the triangle.
- For the narrower family of twice-prime areas, `realized_unbounded` takes the infinitude of such realized 2p as an **explicit hypothesis**. This follows in the literature from [Tian, Theorem 1.1](https://arxiv.org/abs/1210.8231) with k = 0 and residue 6 modulo 8. The analytic input is outside our Lean development. Under this input no fixed denominator cap can cover all realized examples with those two zero counts.

### Executable tests

`reduce_to_squarefree` proves the reduction by rational scaling. `mem_solutions` proves that the finite sets count all triples. Doubling the last coordinate shows that the u = 32 triples correspond to those u = 8 triples with even z, giving `balance_iff`. The evaluator sums over signed y,z bounded by integer square roots and counts x by exact square tests. `fastCount_eq` proves correctness for positive coefficients, including target zero. `pairs_bound` bounds the number of coordinate pairs by m + 4⌊√m⌋ + 1 when b ≥ 2 and u ≥ 8. This estimate concerns candidates, without a bit complexity or runtime claim.

For the geometric test we loop over 1 ≤ d ≤ D. Since the product of the leg numerators is 2sd², we may scan the shorter numerator up to its square root and then test division and the hypotenuse exactly. `boundedSearch_iff` and `boundedHeight_iff_rational` prove soundness and completeness at every finite D. `hasArea_iff_search` proves that an existing triangle will eventually be found. A negative bounded search need not terminate the unbounded search. For a simultaneous scan s ≤ N, `window_iff` proves a second, complete parameter region. The inequalities u³−u ≤ ND² and 3u³ min(v,u−v) ≤ 4ND² restrict the possible pairs to two intervals for each u.

### A finite converse

`small_converse` proves that every positive squarefree s ≤ 200 satisfying balance is a rational right triangle area. The proof checks either a positive certificate or failure of balance for each eligible row. It assumes no rank formula. The companion Python script counts 122 eligible inputs and 73 matches. It regenerates the [certificates](small/small.csv) from a bounded parameter search and 30 additional pairs of Euclid parameters credited to [Mauro Fiorentini](https://www.bitman.name/math/table/29). All denominators are recomputed and the kernel checks the identities. No minimality is claimed for the borrowed examples.

### Relation to previous work

[Tunnell's 1983 paper](https://sites.math.rutgers.edu/~zeilberg/EM22/JT1983.pdf) supplies the counts and the necessary condition. [OpenAI's December 19 manuscript](https://github.com/openai/math/tree/main/preprints/On-the-Birch-and-Swinnerton-Dyer-Conjecture-for-elliptic-curves-over-Q-December-19-2026) gives the motivation and parity normalization. Neither the general converse nor the analytic arguments are formalized here. [Hart, Tornaría and Watkins](https://wrap.warwick.ac.uk/id/eprint/41654/) have computed coefficients to a much larger limit. Related Palomar work covers [a representation map under balance](https://palomar-registry.org/entry?id=PALOMAR-2026-09-07-000010&version=2) and [the residue 3 case](https://palomar-registry.org/entry?id=PALOMAR-2026-12-16-000006&version=1). This development focuses on witness size. No priority, human peer review or registry acceptance is claimed.

### Replay and attribution

Run these commands from the project root. Only Challenge has deliberately omitted proofs. Solution contains all proofs and prints axiom dependencies. The 18 selected targets are in comparator.json.

```sh
lake exe cache get
lake build
python3 audit.py
python3 small/build_small.py
```

Christopher Brock directed the project and is responsible for the formalization. OpenAI Codex agents developed the arguments, wrote the formal and computational proofs, selected examples, performed automated checks and prepared the text. The project uses Mathlib's Pythagorean triple classification and Dirichlet's theorem on primes in arithmetic progressions. The machine comparison covers the Lean statements. External searches and numerical tables are separate computations.
