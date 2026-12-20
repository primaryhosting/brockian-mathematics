# One, three or five eigenvalues for a finite twin-residue graph

The [multiplicity project](../sieve-multiplicities) now proves the full polynomial, all real multiplicities and the graph lifting theorem. Its [verification report](../sieve-multiplicities/VERIFICATION.md) covers a separate set of nine targets.

**Riemann Lab · Christopher Brock · Lean 4.36.0**

Which arithmetic features of a residue ring determine the spectrum of a graph obtained by sieving a cycle? Take any positive multiple M of 15. Retain a residue a when both a and a+2 are units modulo M. Join surviving residues at distance ±3 modulo M. Write A for this adjacency matrix and H for 2I−A. Its diagonal stays two even at isolated vertices.

| Condition on M | Distinct real eigenvalues of H | First example |
| --- | --- | --- |
| Even | 2 | 30 |
| Odd, only prime factors 3 and 5 | 2−√2, 2, 2+√2 | 15 |
| Odd, with a prime factor at least 7 | 2−√2, 1, 2, 3, 2+√2 | 105 |

A change from 15 to 45 leaves the set of eigenvalues unchanged. A change from 15 to 105 adds exactly two. The criterion needs only the parity and prime support of M, even when the modulus contains repeated prime factors.

## Why the occurrence criterion matters

The [earlier research note](https://github.com/primaryhosting/brockian-mathematics/blob/088a840a252e9314353939528e66c65243964c2b/docs/CONSTELLATION-SIEVE-PAPER.md) studies short paths. Its sections 9–11 predate part of the Lean development. The subsequent [graph factorization](https://github.com/primaryhosting/brockian-mathematics/blob/088a840a252e9314353939528e66c65243964c2b/Brockian/ConstellationSpectralFinal.lean#L123) assumes M = 15Q with Q coprime to 15. It identifies five possible values and gives equality when two specified component counts are positive. The proof here determines precisely when those components occur from M itself and removes the coprimality assumption on Q.

For researchers in spectral graph theory and finite sieve models, this gives an exact inverse test on a family of induced graphs. Within the odd family, the presence of eigenvalue 1 alone detects a prime divisor beyond 3 and 5. The proof constructs a witness using congruences without enumerating vertices. It uses elementary ingredients, including the Chinese remainder theorem and the eigenvectors of paths. No priority is claimed. All claims concern finite graphs. Infinitude of twin primes and asymptotic prime counts are outside the work.

## Proof guide to the nine compared declarations

The [statements](Challenge.lean) and [proofs](Solution.lean) use the namespace Wheel.

1. **cap**. Four consecutive survivors are impossible. Modulo five the only permitted residues in step order are 1, 4 and 2 before the run breaks.
2. **pair_iff**. For odd M a maximal two-vertex run exists precisely when some prime p at least seven divides M. Prescribe −6 modulo p and −4 at each other prime divisor. The first two vertices survive. The previous vertex fails modulo five and the next fails modulo p. Conversely, if the prime divisors are only three and five, reducing at those two primes shows that every adjacent pair extends.
3. **H_symm**. Reversing a step preserves adjacency. The matrix is real symmetric.
4. **spec_iff**. A real root of the characteristic polynomial is equivalent to a nonzero eigenfunction on the residues with zero boundary values at every discarded site. This relates the equation used in the proof to the concrete matrix on the surviving vertices.
5. **even_spectrum**. Every survivor is odd and isolated. The residue −1 always survives, so the matrix has eigenvalue two.
6. **odd_spectrum**. The vertices −4, −1, 2 always form a triple for odd M. Their translates by two are also units. Explicit local eigenfunctions realize the three corresponding values, with the two extra values supplied by a maximal pair. A nonzero coordinate of any eigenfunction belongs to a single vertex, pair or triple. The local equations on that run rule out every other eigenvalue.
7. **three_spectrum** specializes the odd classification when the only prime divisors are three and five.
8. **five_spectrum** gives the full set of five values when a larger prime divides the odd modulus.
9. **spectrum_size** counts the distinct real roots in all three cases. The square root of two exceeds one, so the five displayed values are distinct.

The earlier component factorization and this proof have separate implementations. The current file does not import the earlier project. We make no claim of a Lean equivalence between the two codebases. Eigenvalue multiplicities and general product formulas for run counts are outside these nine targets.

## Reproduce

Run the following in the pinned project. Challenge contains deliberate theorem holes. All proofs are in Solution.

```sh
lake exe cache get
lake build
python3 audit.py
python3 wheel_check.py
```

[The exact finite checks](wheel_check.py) compute connected components and compare their counts with arithmetic products for every positive multiple of 15 through 15,000. Of the 1,000 cases, 500 have one distinct value, 19 have three and 481 have five. For M = 105 the script also checks the full characteristic polynomial by fraction-free elimination at 16 integers for a degree-15 polynomial. See [the saved results](wheel_results.txt). The experiments are separate from the Lean proofs.

Christopher Brock directed this work and maintains the project. OpenAI Codex agents developed the argument and wrote the proofs, computations and exposition. No independent human peer review, registry acceptance or endorsement is claimed. MIT license.
