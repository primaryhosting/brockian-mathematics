# Tunnell counts and the size of a rational right triangle

Riemann Lab · Christopher Brock · 20 December 2026

[Open the offline lab](Riemann_Lab_Triangle_Heights.html) · [Explore the lab online](https://torus.riemannlab.com/labs/congruent-numbers) · [Inspect the separate 18-statement proof package](https://github.com/primaryhosting/brockian-mathematics/tree/1a529455609e9211bb97a3993c876329ecf8b595)

**Choose any positive integer K.** In each residue class 5, 6 and 7 modulo 8 there are arbitrarily large squarefree rational triangle areas where both Tunnell counts vanish and the least common denominator is arbitrarily large and divisible by K. [The main theorem](Divisibility.lean) combines a [prime in an arithmetic progression](Progression.lean) with [an exact construction](SharpFamily.lean). This result uses Dirichlet’s theorem in Mathlib and has no rank hypothesis. [Read the illustrated note](Riemann_Lab_Triangle_Heights.pdf).

**Areas 41 and 65 give identical counts, yet their smallest common denominators are 60 and 6.** Both areas are 17 modulo 24 and both have representation counts 32 and 16. A common denominator must clear all three sides of the same rational right triangle. Lean proves these minima and shows why the residue and two counts alone cannot determine the minimum.

## What is proved

For a positive squarefree area s, use (m,b) = (s,2) when s is odd and (s/2,4) when s is even. Write Rᵤ for the number of signed ordered integer triples solving x² + by² + uz² = m. The test asks whether R₈ = 2R₃₂.

- [Exact examples](ExactExamples.lean) verifies that areas 6 and 28,806 both have counts (0,0) and residue 6 modulo 24, yet minima 1 and 980. It also proves the minimum 6,096 for area 225,799.
- [Counting](FastCount.lean) proves an executable evaluator equals the full representation count. [Separation](Separation.lean) proves the 41 and 65 example.
- [Height search](HeightSearch.lean) decides whether any triangle exists within a specified common denominator bound D. [Euclid’s parametrization](Euclid.lean) gives an equivalent search over a restricted region. For every prime p dividing s, [the denominator bound](PrimeHeight.lean) gives p³ − p ≤ 4sD² whenever the search succeeds. Area 34 attains equality at p = 17 and D = 6.
- [The finite converse](SmallConverse.lean) proves that every positive squarefree s ≤ 200 passing the test is a rational right triangle area. [A separate result for twice-prime areas](HeightConsequence.lean) takes an explicit infinitude hypothesis. Its analytic input lies outside this development.

## Benchmark and certificates

Two integer computations agreed on all 607,926 positive squarefree inputs through 1,000,000. Of these, 303,979 had two zero counts, 28,733 passed with positive counts and 275,214 failed. The normalized nonzero entries matched all 247 entries in Table 1 of [Tunnell’s 1983 paper](https://sites.math.rutgers.edu/~zeilberg/EM22/JT1983.pdf#page=10).

The [bounded search](heights/README.md) found 17,187 squarefree areas using D = 1,000,000. Thirty further examples with larger denominators bring the total to 17,217. Each `triangles.csv` row s,a,b,c,d represents sides a/d, b/d and c/d. The generated Lean module checks every row and proves the scaling rule. Integer scaling covers 55,521 distinct areas through one million, including the originals.

The benchmark totals, search execution and minima in the large table are computational results. The kernel checks the listed triangle certificates and the stated theorems. No minimum is claimed for the 30 supplemental examples. A negative bounded search leaves open the possibility of a larger denominator. This companion makes no claim to prove the general converse, verify a rank conjecture or establish priority.

The standalone HTML contains the verified CSV and the [interactive component](CongruentNumberLabPage.tsx) used on Riemann Lab. Download it and open the file in a modern browser. The interactive controls work offline. Source links require a network connection.

The [36 demonstrations](construction.csv) use K from 1 through 12 and each of the three residues. Run `python3 construct.py` to reproduce them using only the Python standard library. Each row lists the common denominator and the three numerators. These demonstrations can exceed the area limit of the separate one-million benchmark.

## Replay

Run inside this directory with a C++17 compiler, Python 3.11 or newer, NumPy, and Lean 4.36.0. Source-only distributions may omit the largest generated files. GitHub distributes the 16 MB table in compressed form. Use `gzip -dc counts.csv.gz > counts.csv` to unpack it, or run the replay. The offline kit includes counts.csv already. The replay regenerates all seven files in `GENERATED.sha256` and overwrites existing copies, including `CertifiedAreas.lean`.

```sh
python3 -m pip install -r requirements.txt
sh replay-data.sh
sha256sum -c GENERATED.sha256
lake exe cache get
lake build
```

On macOS, `shasum -a 256 -c GENERATED.sha256` performs the checksum step. The data replay runs the independent checks in `verify.py` and `heights/audit_height.py`. Lake builds all fifteen modules separately from the data checks. [Summary](summary.json) · [Data replay](replay-data.log) · [Certificate axiom report](certs.log).

## Credit

Christopher Brock directed the project. OpenAI Codex agents developed the proofs, code, experiments and exposition. The formalization uses Mathlib’s Pythagorean triple classification. [Mauro Fiorentini’s table](https://www.bitman.name/math/table/29) supplied 30 pairs of Euclidean parameters for [the small cases](small/build_small.py). We recomputed the denominators and verified the identities. [OpenAI’s December 19 manuscript](https://github.com/openai/math/tree/main/preprints/On-the-Birch-and-Swinnerton-Dyer-Conjecture-for-elliptic-curves-over-Q-December-19-2026) motivated the comparison. See the [MIT license](LICENSE).
