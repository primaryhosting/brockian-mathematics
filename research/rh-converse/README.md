# What the Brockian operator criterion requires

[Lean source](RHConverseBrockianSystem.lean) · [Local replay](replay.txt) · [Reproduce](#reproduce) · [Original criterion](../../Brockian/RiemannScaffold.lean)

**The criterion is equivalent to the Riemann hypothesis on a specific Hilbert space.** The construction starts with the nontrivial zeros of the Riemann zeta function. A diagonal operator on those coordinates is always available. Requiring it to be symmetric imposes exactly the missing condition that every zero lie on the critical line.

This gives a way to assess a proposed spectral model. Closedness, a compact inverse at $i$ and a unitary reflection all hold here without using RH. The additional condition to establish is reality of the eigenvalues, or an operator property that forces it. The argument supplies no proof of RH.

## One coordinate explains the bound

For a nontrivial zero $\rho=\beta+i\gamma$, the required eigenvalue is

$$t(\rho)=-i(\rho-\tfrac12)=\gamma+i(\tfrac12-\beta).$$

The adjoint has the conjugate coefficient. On the corresponding unit vector $e_\rho$ their difference has size

$$\|(T-T^*)e_\rho\|=|t(\rho)-\overline{t(\rho)}|=2|\beta-\tfrac12|.$$

![A hypothetical input 0.70 + 0.30i maps to 0.30 − 0.20i. Its distance from its conjugate is 0.40.](coordinate-map.svg)

For example, the hypothetical input $0.70+0.30i$ has horizontal displacement $0.20$. The difference of the two diagonal coefficients has norm $0.40$. This example illustrates the coordinate map only. It makes no assertion that the input is a zeta zero.

For **every** $\varepsilon\ge0$, all zeros lie within $\varepsilon$ of the critical line if and only if multiplication by $t-\overline{t}$ extends to a bounded operator of norm at most $2\varepsilon$. The forward estimate uses coordinatewise domination. The reverse estimate tests the operator on each unit vector. The critical strip gives a bound of 1 without assuming RH. At $\varepsilon=0$ the condition becomes RH.

## The exact construction

Let $Z$ be the subtype of zeros in Mathlib’s `RiemannHypothesis`, excluding the trivial negative even zeros and the pole. Use $H=\ell^2(Z;\mathbb C)$ and the maximal domain

$$D(T)=\{x\in H:(t(\rho)x_\rho)_{\rho\in Z}\in H\},\qquad (Tx)_\rho=t(\rho)x_\rho.$$

Finite coordinate sums are dense. Truncating a vector and its image together proves that their graph pairs span a dense subspace of the graph. Testing the adjoint on a coordinate determines its value, and square summability gives the full adjoint domain. Since conjugation preserves absolute value, $D(T^*)=D(T)$.

Assume RH. The symbol is real, so $T$ is symmetric. Each unit coordinate realizes its prescribed eigenvalue. Symmetry implies reality of every point eigenvalue by the original inner product argument. This fills all five fields of `BrockianSystem`. Conversely, the existing `RH_of_BrockianSystem` extracts RH from any such witness.

| Question | Lean result | Scope |
|---|---|---|
| Can we construct the original bundle? | `brockianSystem_of_riemannHypothesis` | Assumes Mathlib’s RH |
| Is the hypothesis exactly as strong as existence? | `nonempty_brockianSystem_iff_riemannHypothesis` | Proves the equivalence on this space |
| What is the actual adjoint? | `Diagonal.adjoint_op`, `Diagonal.adjoint_domain` | Conjugate multiplication, same domain |
| Do the basis data determine the operator? | `Diagonal.graph_core`, `Diagonal.unique_closed_symmetric` | Yes for a closed symmetric realization with those prescribed coordinate pairs |
| Are there extra eigenvalues? | `zeroOperator_point_iff`, `zeroOperator_eigen_line` | Each eigenvalue comes from a unique zero location. Each eigenspace is a coordinate line |
| What does the functional equation supply? | `reflection_domain_iff`, `reflection_anticommutes` | The involutive unitary $U$ preserves the domain and $TU=-UT$ |
| How do finite counts compare? | `finite_point_window`, `point_count_eq` | Distinct locations with bounded absolute height match the corresponding point eigenvalues |
| Where is the shifted inverse compact? | `zeroOperator_compactInverse_iff`, `zeroOperator_compactInverse_I` | Exactly off the point eigenvalues, in particular at $i$ |
| What still requires RH? | `zeroOperator_selfAdjoint_iff`, `riemannHypothesis_iff_nonreal_resolvent` | Self-adjointness and compact invertibility at all nonreal shifts are each equivalent to RH |
| How far is the model from symmetry? | `height_defect_norm`, `zero_band_iff_defect`, `height_defect_on_domain`, `bounded_height_defect` | Exact two-way band estimate and unconditional bound |

### Why the compact inverse exists

For $\mu$ outside the point eigenvalues, the candidate inverse multiplies each coordinate by $1/(t(\rho)-\mu)$. For each positive threshold, the coefficients above that threshold occur only in a bounded height window. Zeta has finitely many zero locations there. Finite-coordinate truncations therefore converge in operator norm to a compact operator. The proof checks both inverse identities, including that its range lies in the domain of $T$. The predicate `Diagonal.CompactInverseAt` spells out these identities for a partial linear map.

## Review of the original specification

- `LinearPMap` permits unbounded operators. Its type alone does not prove that this operator is unbounded.
- `eigen_of_zero` requires an eigenvector for each zero. It allows additional eigenvalues. The reverse correspondence and the coordinate-line statement are separate results for this model.
- `spectrum_real` follows from `symm` for point eigenvalues. The construction retains the original field and fills it with `symmetric_eigenvalue_im_zero`.
- The repository’s pointwise product defining $\xi$ vanishes at 0 and 1 under Lean’s totalized operations. The zero correspondence explicitly excludes both endpoints.
- The index set has one coordinate per distinct location. The proof says nothing about analytic simplicity, multiplicities in the zeta zero-counting formula, or a pentagonal realization of the zeros.

## A test for the next Brockian construction

Start with an operator specified independently of the zero set. Prove symmetry on its own domain. Then identify eigenvectors at the prescribed parameters without assuming their reality. That last correspondence would carry the substantive new mathematical burden. A finite pentagon calculation, a count of distinct locations or an external proof of RH would answer different questions.

Formalization developed with AI assistance for Christopher Brock’s Brockian Mathematics program. The theorem count describes Lean declarations, including supporting lemmas. No priority or novelty claim is made.

## Reproduce

On 22 December 2026 both the imported module and the standalone build passed Lean 4.32.0 with Mathlib v4.32.0 (commit `81a5d257c8e410db227a6665ed08f64fea08e997`). The local check used the pinned compiler with prebuilt Mathlib and explicit Lean search paths. The commands below use Lake to set up those paths.

The [replay script](replay.py) compiles with implicit variable creation disabled, runs the repository lint, replays the module with Lean’s own `leanchecker`, type-checks the two declarations against `_root_.RiemannHypothesis`, and checks `#print axioms` for all 59 public theorems in the extension plus `canonicalSystem` and the original implication. The [transcript](replay.txt) identifies the source by SHA-256. The permitted dependencies are `propext`, `Classical.choice` and `Quot.sound`. The script also rejects proof holes, declared axioms, native decision procedures and heartbeat overrides.

**Status** — Local Lean checks passed, including zero lint findings. The separate authenticated AXLE check remains outstanding. Lean’s own replay rechecks the module over its imports. It does not certify those imports using an independent kernel. No verified-core, discharge or Palomar status is claimed.

From the repository root with the pinned toolchain installed, run

```sh
lake exe cache get
lake build Brockian.RiemannXiFunctionalEquation
lake env python3 research/rh-converse/replay.py
```

The module imports [the functional equation](../../Brockian/RiemannXiFunctionalEquation.lean), which imports the original scaffold. It is outside the `Brockian` build target. Reference revision [fd774550](https://github.com/primaryhosting/brockian-mathematics/tree/fd774550a3e181cf73948ed36bbdded9f2617847).
