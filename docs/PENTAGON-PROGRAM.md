# Pentagonal spectral geometry

**Riemann Lab · Flagship research program · 21 December 2026**

Start with a five-cycle. Its first positive Laplacian eigenvalue is λ = 3 − φ, about 1.381966. Where else does this value appear? How close to uniform must the edge weights be to keep the gap near its optimum? What happens if we simply reorder the same five weights?

| Study | Public experiment | Proof and scope | Independent calculation |
| --- | --- | --- | --- |
| 01 · Recognition | [Hear a pentagon](https://torus.riemannlab.com/share/pentagon.html) | [Paired units and four prime classes](../research/pentagon-spectrum/VERIFICATION.md) | [1,226 primes](../research/pentagon-spectrum/experiments.txt) |
| 02 · Stability | [Change five weights](https://torus.riemannlab.com/share/pentagon-weights.html) | [A quantitative inverse estimate](../research/pentagon-stability/VERIFICATION.md) | [1,001 weight assignments and 101 wave parameters](../research/pentagon-stability/experiments.txt) |
| 03 · Fourier stability | [Second cosine](../research/cycle-fourier) | [Rigidity and Fourier correction](../research/cycle-fourier/VERIFICATION.md) | [Cycles of size 3–32](../research/cycle-order/experiments.txt) |
| 04 · Quadratic loss | [First cosine](../research/cycle-wave) | [Gap stability and a 4.7% threshold](../research/cycle-wave/VERIFICATION.md) | [Shared grid of 22,620 assignments](../research/cycle-order/check_cycles.py) |
| 05 · Reordering | [Same weights, different order](../research/cycle-order) | [Unbounded loss ratios](../research/cycle-order/VERIFICATION.md) | [70 additional pairs](../research/cycle-order/experiments.txt) |
| 06 · Coupled systems | [Matching modes](../research/coupled-stability/coupled-pentagons.svg) | [Sharp two-ring bound and five affine tests](../research/coupled-stability/VERIFICATION.md) | [Exact arithmetic](../research/coupled-stability/experiments.txt) |

## Two coupled pentagons

![The matching first modes on two unit rings lower the best bound from L to L minus b.](../research/coupled-stability/coupled-pentagons.svg)

In [Study 06](../research/coupled-stability), give each ring a signal whose five values sum to zero. The interaction subtracts twice the coupling strength b times the dot product of those signals. For unit edge weights, the exact lower bound per unit of squared signal is λ − b. Matching first modes attain it. We also prove the sharp bound for rings with different minimum edge weights.

The same two-variable comparison leads to [five tests for uncertain matrices](../research/coupled-stability/VERIFICATION.md#try-a-matrix). We check the comparison arithmetic from [De Luca, Silverstein and Torroba, §5.1.2](https://arxiv.org/abs/2612.30255v1) and determine exactly when its printed displacement and energy limits would cease to hold under an independent model of coefficient uncertainty. Their physical estimates are inputs. The pentagons are a separate application.

## The pentagon example

![The edge order changes from A B C C B to A C B B C with the same five weights.](../research/cycle-order/pentagon-order.svg)

For each edge indexed by i from 0 to 4, set its weight to 1 + 0.001 cos(2πi/5). Reassign the weights in the order 0, 2, 4, 1, 3. The graph stays fixed. Its edges carry exactly the same multiset of weights, so their mean and variance are unchanged.

The reference gap is λ. For each arrangement subtract its weighted Laplacian gap from λ to find the loss. The [Lean theorem](../research/cycle-order/Challenge.lean) proves that the second loss is at least 125 times the first, which is strictly positive. An independent [integer-arithmetic check](../research/cycle-order/check_pentagon.py) places the factor strictly between 1,236 and 1,237 for these exact weights. A floating-point eigensolver gives about 1,236.067. The factor compares losses. Both gaps are close to λ.

For any odd cycle with at least five edges, the two arrangements correspond to the first and second cosine waves. At positive amplitude t up to 1/4, the first loss scales quadratically in t and the second linearly. The proved ratio is between 1/(8t) and 5/t. Consequently no fixed factor bounds the loss ratio even in an arbitrarily small neighborhood of unit weights.

## Palomar intake revisions

Use these six isolated source revisions for new records. Each has its own comparator path at the repository root. The previous square-tensor registration keeps its original path.

| Study | Source | Configuration | Mechanical report |
| --- | --- | --- | --- |
| Recognition | [`1288a451cfd85385529542624519971ed5d55308`](https://github.com/primaryhosting/brockian-mathematics/tree/1288a451cfd85385529542624519971ed5d55308) | `pentagon-spectrum.comparator.json` | [9 statements](../research/pentagon-spectrum/receipts/intake.json) |
| Stability | [`f70e583150bd8460dfe22ab22b26ebaa25a961c4`](https://github.com/primaryhosting/brockian-mathematics/tree/f70e583150bd8460dfe22ab22b26ebaa25a961c4) | `pentagon-stability.comparator.json` | [6 statements](../research/pentagon-stability/receipts/intake.json) |
| Fourier stability | [`49eeb4316ecf0147f542c6c2f6ca159762e2dde1`](https://github.com/primaryhosting/brockian-mathematics/tree/49eeb4316ecf0147f542c6c2f6ca159762e2dde1) | `cycle-fourier.comparator.json` | [9 statements](../research/cycle-fourier/receipts/preflight.json) |
| Quadratic loss | [`f289b18ee7fb040fc9cf4cb6758805d498e87f51`](https://github.com/primaryhosting/brockian-mathematics/tree/f289b18ee7fb040fc9cf4cb6758805d498e87f51) | `cycle-wave.comparator.json` | [6 statements](../research/cycle-wave/receipts/preflight.json) |
| Reordering | [`0a48d735adf1f3d571e913f5b76bb85927bafa13`](https://github.com/primaryhosting/brockian-mathematics/tree/0a48d735adf1f3d571e913f5b76bb85927bafa13) | `cycle-order.comparator.json` | [5 statements](../research/cycle-order/receipts/preflight.json) |
| Coupled systems | [`c432137ebcf20c0bc2c7d6df54b1e43b2e70e047`](https://github.com/primaryhosting/brockian-mathematics/tree/c432137ebcf20c0bc2c7d6df54b1e43b2e70e047) | `coupled-stability.comparator.json` | [15 statements](../research/coupled-stability/receipts/preflight.json) |

Across the six studies the reports cover **50 selected declarations**, including 15 in Study 06. Study 05 builds on the arguments in 03 and 04. The count describes named declarations. It makes no claim about the number of discoveries. Rechecks of the first two studies are counted once. The reports establish project-run mechanical verification. Only public Palomar identifiers establish registration.

## What connects the results

At modulus 39 the paired-unit graph has paths with four and seven vertices. The four-vertex path contributes λ even though the graph has no pentagon. At 195 the extra factor of five cuts every path too short. The occurrence of that single number cannot identify a graph.

Now fix the graph to be a five-cycle, allow nonnegative edge weights of average one and measure its second Laplacian eigenvalue g. If g is at least 99.9% of λ, the root mean square deviation of the weights from one is below 5% by the original estimate. Study 04 proves the sharper threshold of 4.7%. This is an average across edges. Study 05 holds the entire list of weights fixed and changes only their assignment to edges.

The first study uses twice the identity minus adjacency even at path endpoints. Studies 02–05 use the weighted degree matrix minus weighted adjacency through its Rayleigh form. Study 06 adds an explicit bilinear coupling to the two ring energies. Both conventions agree on the regular unit pentagon.

## Reproduce it

From the repository root, with Python 3.9 or newer and no extra packages, run

```sh
python3 -I research/pentagon-spectrum/check_golden_paths.py 10000
python3 -I research/pentagon-stability/check_weights.py
```

The exact pentagon and coupled-system comparisons also use the Python standard library.

```sh
python3 -I research/cycle-order/check_pentagon.py
python3 -I research/coupled-stability/check_bounds.py
python3 -I research/coupled-stability/compare.py
```

For the larger grid across Studies 03–05, use Python 3.9 or newer with NumPy installed. The shared [numerical check](../research/cycle-order/check_cycles.py) projects each weighted Laplacian onto the subspace of mean-zero vectors and diagonalizes the result. It includes rotations and signed examples. Tiny losses are sensitive to floating-point rounding.

```sh
python3 -I research/cycle-order/check_cycles.py
```

For Lean, follow the pinned standalone revisions in each study. The executable illustrations use different calculations from the formal proofs. Listen at any pitch or leave sound off. The mapping to 440 Hz is a display choice.

## Next research question

Which ordering maximizes the spectral gap for a prescribed multiset of five positive weights? Start with the profiles in Study 05, enumerate the inequivalent arrangements up to rotation and reflection, then seek a proof across an interval of amplitudes. Comparing two orderings leaves the global optimum open.

## Release standard

Christopher Brock directs and maintains the work. OpenAI Codex agents developed the mathematical arguments, Lean files, tests and text. For each study, publish the assumptions, exact declaration list, immutable source revision, checker output and independent reproduction path. Label a registry entry only after it has a public identifier. The [earlier index](VERIFICATION-INDEX.md) separates project records from corpus-wide claims.

These are finite spectral results. The work makes no claim about zeta zeros, infinitely many twin primes or mathematical priority. For a reusable release process see [QuantumProof](../tools/proofcheck/PILOT.md).
