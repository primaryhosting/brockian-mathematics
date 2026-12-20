# Exact eigenvalue multiplicities and squarefree reduction for twin-residue graphs

**Riemann Lab · Christopher Brock · Lean 4.36.0**

For a positive multiple M of 15, keep the residues a for which a and a+2 are both units modulo M. Join surviving residues a step of three apart in either direction. Write A for adjacency and H = 2I − A. The diagonal is two even at endpoints and isolated vertices.

The [earlier classification](https://github.com/primaryhosting/brockian-mathematics/tree/15685ee6dd644d7bfc8e4a83d4c2e86a961f01dc) determines which real eigenvalues occur. Here three products of small local counts give **all algebraic multiplicities**. The proof also identifies the entire graph as disjoint copies of a smaller graph. This offers a way to study a family of finite sieve graphs without constructing a matrix whose size grows with the modulus.

## The formula

Let r be the product of the distinct prime divisors of M and D = M/r. For any finite set S of natural offsets, let νₚ(S) count the distinct residues occupied by S modulo p. Define F(S) as D times the product of p − νₚ(S) over the primes dividing M. Then

- V = F({0, 2}) counts surviving vertices.
- E = F({0, 2, 3, 5}) counts consecutive pairs in the +3 direction.
- T = F({0, 2, 3, 5, 6, 8}) counts consecutive triples.

These are window counts. A triple contains two consecutive pairs. The numbers of one-, two- and three-vertex components are V + T − 2E, E − 2T and T, respectively. The characteristic polynomial is

$$
\chi_M(X)=(X-2)^{V+2T-2E}\big[(X-1)(X-3)\big]^{E-2T}(X^2-4X+2)^T .
$$

| Eigenvalue | 2 − √2 | 1 | 2 | 3 | 2 + √2 |
| --- | ---: | ---: | ---: | ---: | ---: |
| Algebraic multiplicity | T | E − 2T | V + 2T − 2E | E − 2T | T |
| M = 15 | 1 | 0 | 1 | 0 | 1 |
| M = 30 | 0 | 0 | 3 | 0 | 0 |
| M = 105 | 1 | 4 | 5 | 4 | 1 |
| M = 735 | 7 | 28 | 35 | 28 | 7 |

Every other real number has multiplicity zero. A zero exponent means the corresponding factor is absent. The proof adds the positive terms before natural-number subtraction and derives each exponent from actual path counts, including the boundary case M = 15.

## What the nine compared statements prove

See the [specification](Challenge.lean) and [proofs](Solution.lean) in namespace Wheel.

1. **survivors_formula** counts translates for every positive modulus and every finite set of natural offsets. At a prime power, reduction gives equal-sized fibers and the offsets forbid νₚ distinct classes. The Chinese remainder theorem combines those counts.
2. **index_paths** identifies the actual surviving vertices with path starts and positions. The only possible residues modulo five occur in +3 order as 1, 4, 2. Four consecutive survivors are impossible. The indexing preserves and reflects the oriented step relation.
3. **component_counts** derives the three path counts and the central exponent by counting overlapping windows. This also shows why the subtraction formulas are valid.
4. **characteristic** reindexes H, proves entries between different paths vanish, factors the determinant into path polynomials and groups the factors by size.
5. **multiplicity** computes the root multiplicity for every real x. It splits the quadratic over the reals and handles exponents equal to zero.
6. **accounts_for_all** proves the multiplicities sum to the cardinality of the vertex type.
7. **characteristic_lift** proves χ_M = (χ_r)^D.
8. **multiplicity_lift** proves every real multiplicity is D times its value at r.
9. **graph_lift** proves a stronger structural statement. There is a bijection onto D copies of the graph at r. Its second coordinate is reduction modulo r. A +3 step upstairs is exactly a +3 step in the same copy downstairs. The formal statement takes the divisibility r ∣ M explicitly to construct the reduction map.

For example, the path 101, 104, 2 modulo 105 has seven lifts modulo 735. One is 101, 104, 107. The label belongs to the start, so the whole path stays in the same copy even when it crosses a multiple of 105. The equivalence does not specify a unique ordering of labels.

## Provenance and scope

This formalizes the [lifting note](https://github.com/primaryhosting/brockian-mathematics/blob/b4e6cc251fba30432c02a2e09de2b0e4f6fed679/palomar/sieve-spectrum/LIFTING.md). The earlier [factorization](https://github.com/primaryhosting/brockian-mathematics/blob/088a840a252e9314353939528e66c65243964c2b/Brockian/ConstellationSpectralFinal.lean) assumed M = 15Q with Q coprime to 15. It used component counts. The earlier [sieve counts](https://github.com/primaryhosting/brockian-mathematics/blob/088a840a252e9314353939528e66c65243964c2b/Brockian/SieveSpectrumCounts.lean) provided related local calculations. Here a direct proof connects arbitrary prime powers to the actual matrix. There is no formal equivalence claim between the different Lean codebases.

The results concern finite residue graphs. They give no estimate for the distribution of actual primes and do not imply infinitely many twin primes. No novelty, human peer review or registry acceptance is claimed.

## Replay

Run these commands in this directory using the pinned toolchain.

```sh
lake exe cache get
lake build
python3 audit.py
python3 check_multiplicities.py
```

Challenge contains the deliberate proof holes for statement comparison. Solution contains all proofs. The additional Lean theorem `Wheel.examples` verifies the numerical exponents for 105 and 735. It is outside the nine compared targets.

The independent [Python check](check_multiplicities.py) uses the standard library. It compares direct graph counts with the formulas for all 1,000 positive multiples of 15 up to 15,000, including 620 with repeated prime factors. It evaluates integer determinants at degree plus one distinct points for each of 22 moduli, including 105, 315 and 735. See [saved results](check_multiplicities.txt).

Christopher Brock directed the project and is its responsible maintainer. OpenAI Codex agents developed the arguments, Lean proofs, tests and exposition. MIT license.
