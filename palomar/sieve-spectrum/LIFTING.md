# Why changing 105 to 735 multiplies every multiplicity by seven

The [multiplicity project](../sieve-multiplicities) now proves the full polynomial, all real multiplicities and the graph lifting theorem. Its [verification report](../sieve-multiplicities/VERIFICATION.md) covers a separate set of nine targets.

**An informal extension by Riemann Lab.** Christopher Brock directed the work. OpenAI Codex developed the argument and test. The nine Lean statements in [Solution.lean](Solution.lean) classify distinct real eigenvalues. The lifting and multiplicity formulas below are mathematical arguments with a separate [computational test](lift_check.py). They are outside that comparison.

Let $M$ be a positive multiple of 15 and let $r$ be the product of its distinct prime factors. Put $D=M/r$. As in the [sieve project](README.md), keep $a$ precisely when both $a$ and $a+2$ are units. Join survivors a step of three apart, and write $H_M=2I-A_M$.

**Claim.** The graph for $M$ is isomorphic to a disjoint union of $D$ copies of the graph for $r$. In particular, for $\chi_M(X)=\det(XI-H_M)$,

$$
\chi_M(X)=\chi_r(X)^D.
$$

Thus every eigenvalue stays in place and every multiplicity is multiplied by $D$. This is stronger than equality of the distinct spectra. A general graph covering can change the spectrum. Here the short path structure forces the covering to split into copies.

## Proof

Reduction modulo $r$ preserves survival in both directions because the prime divisors are the same. It also commutes with adding and subtracting three. An ambient cycle has length $M/3$ or $r/3$, both at least five. Modulo five the only consecutive allowed residues in step order are 1, 4 and 2. Every connected component therefore has a unique starting vertex whose predecessor fails, and one, two or three vertices in total.

Each start $a$ modulo $r$ has exactly $D$ lifts $a+jr$ modulo $M$ for $0\le j<D$, using the representative $0\le a<r$. Every lift is a start, and its path has exactly the same length. Conversely every start upstairs reduces to a start downstairs. The lifted paths partition the surviving vertices. Label all vertices in a lifted path by the lift index of its **start**, even if later vertices wrap around. At each fixed label the projection is an isomorphism onto the base graph. This proves the claim and makes $H_M$ block diagonal after a permutation of vertices.

## Example

| Modulus | Singletons | Pairs | Triples | Multiplicities in increasing eigenvalue order |
| --- | ---: | ---: | ---: | --- |
| 105 | 4 | 4 | 1 | 1, 4, 5, 4, 1 |
| 735 | 28 | 28 | 7 | 7, 28, 35, 28, 7 |

The base path $101,104,2$ modulo 105 illustrates why the label belongs to the start. Its lift starting at 101 modulo 735 ends at 107, which reduces to 2. The label remains unchanged even as the path crosses a multiple of 105.

## From starts to the full polynomial

Let $R_k$ count all starting positions of $k$ consecutive survivors, including those inside longer runs. Each maximal triple contributes three vertices, two consecutive pairs and one triple. Each maximal pair contributes two vertices and one consecutive pair. Hence the component counts are $c_3=R_3$, $c_2=R_2-2R_3$ and $c_1=R_1-2R_2+R_3$. Multiplying the characteristic polynomials of the three path matrices gives

$$
\chi_M(X)=(X-2)^{c_1+c_3}[(X-1)(X-3)]^{c_2}(X^2-4X+2)^{c_3}.
$$

To obtain the run counts directly, let $\nu_p(k)$ count the distinct offsets $3i$ and $3i+2$ modulo $p$ for $0\le i<k$. A starting residue must avoid the negatives of those offsets. The Chinese remainder theorem gives independent choices modulo each prime. Every choice modulo $r$ lifts $D$ times. Thus

$$
R_k=D\prod_{p\mid r,\ p\text{ prime}}(p-\nu_p(k)).
$$

## Reproduce the checks

Run `python3 lift_check.py` alongside `wheel_check.py`. It verifies the projection, each path's adjacencies, and the number of lifts of every individual component for the first 1,000 positive multiples of 15. Of these, 620 have $D>1$. The checks covered 609,222 paths, counting singletons. The separate command `python3 wheel_check.py` compares the run product formulas with direct component counts over the same range and checks the degree-15 polynomial at 105.
