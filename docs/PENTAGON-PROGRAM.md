# Pentagonal spectral geometry

**Riemann Lab · Flagship research program · 21 December 2026**

Start with a five-cycle. Its first positive Laplacian eigenvalue is λ = 3 − φ, about 1.381966. We use that exact value to ask two questions. Where else does it appear? How much geometric information survives when the value changes slightly?

| Study | Public experiment | Proof and scope | Independent calculation |
| --- | --- | --- | --- |
| 01 · Recognition | [Hear a pentagon](https://torus.riemannlab.com/share/pentagon.html) | [Paired units and four prime classes](../research/pentagon-spectrum/VERIFICATION.md) | [1,226 primes](../research/pentagon-spectrum/experiments.txt) |
| 02 · Stability | [Change five weights](https://torus.riemannlab.com/share/pentagon-weights.html) | [A quantitative inverse estimate](../research/pentagon-stability/VERIFICATION.md) | [1,001 weight assignments and 101 wave parameters](../research/pentagon-stability/experiments.txt) |

## Palomar intake revisions

Use these two isolated source revisions for new records. Each has its own comparator path at the repository root. The previous square-tensor registration keeps its original path.

| Study | Source | Configuration | Mechanical report |
| --- | --- | --- | --- |
| Recognition | [`1288a451cfd85385529542624519971ed5d55308`](https://github.com/primaryhosting/brockian-mathematics/tree/1288a451cfd85385529542624519971ed5d55308) | `pentagon-spectrum.comparator.json` | [9 statements](../research/pentagon-spectrum/receipts/intake.json) |
| Stability | [`f70e583150bd8460dfe22ab22b26ebaa25a961c4`](https://github.com/primaryhosting/brockian-mathematics/tree/f70e583150bd8460dfe22ab22b26ebaa25a961c4) | `pentagon-stability.comparator.json` | [6 statements](../research/pentagon-stability/receipts/intake.json) |

Each report repeats the original mathematical checks using the named path. The two additional runs do not increase the number of selected statements.

## What connects the results

At modulus 39 the paired-unit graph has paths with four and seven vertices. The four-vertex path contributes λ even though the graph has no pentagon. At 195 the extra factor of five cuts every path too short. The occurrence of that single number cannot identify a graph.

Now fix the graph to be a five-cycle, allow nonnegative edge weights of average one and measure its second Laplacian eigenvalue g. If g is at least 99.9% of λ, the root mean square deviation of the weights from one is below 5%. We can infer something about shape once we specify the family. The squared deviation estimate and an explicit perturbation family quantify the inference.

The first study uses twice the identity minus adjacency even at path endpoints. The second uses the actual weighted degree matrix minus weighted adjacency. Both conventions agree on the regular unit pentagon.

## Reproduce it

From the repository root, with Python 3.9 or newer and no extra packages, run

```sh
python3 -I research/pentagon-spectrum/check_golden_paths.py 10000
python3 -I research/pentagon-stability/check_weights.py
```

For Lean, follow the pinned standalone revisions in each study. The executable illustrations use different calculations from the formal proofs. Listen at any pitch or leave sound off. The mapping to 440 Hz is a display choice.

## Next research question

For a fixed cycle with n vertices and total weight n, determine how the best constant in a bound of the form ∑(wᵢ−1)² ≤ Cₙ(λₙ−g) depends on n. Begin with seven vertices. First check whether the uniform optimizer is unique, then seek an explicit estimate and an example forcing its order. Keep a counterexample if a proposed extension fails. This is a research question.

## Release standard

Christopher Brock directs and maintains the work. OpenAI Codex agents developed the mathematical arguments, Lean files, tests and text. For each study, publish the assumptions, exact declaration list, immutable source revision, checker output and independent reproduction path. Label a registry entry only after it has a public identifier. The [earlier index](VERIFICATION-INDEX.md) separates project records from corpus-wide claims.

These are finite spectral results. Neither study asserts a theorem on zeta zeros or the infinitude of twin primes. Neither includes a priority claim. For a reusable release process see [QuantumProof](../tools/proofcheck/PILOT.md).
