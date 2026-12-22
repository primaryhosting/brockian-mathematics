# Brockian Mathematics

**Riemann Lab · Flagship research program · Pentagonal spectral geometry**

**How much does the order of five weights matter?** With all five edge weights within 0.1% of one, a specific rearrangement increases the loss from the optimal pentagon spectral gap by **at least 125 times**. On any fixed odd cycle with at least five edges, the loss ratio can exceed any prescribed factor, even as the weights approach one. Both absolute losses tend to zero in this family.

[See the two arrangements](research/cycle-order/pentagon-order.svg) · [Read the theorem](research/cycle-order) · [Check the proof](research/cycle-order/VERIFICATION.md)

| Study | Experiment | Formal result |
| --- | --- | --- |
| 01 · Recognition | [Play 39 and 195](https://torus.riemannlab.com/share/pentagon.html) | [Nine statements](research/pentagon-spectrum) classify the primes above five whose paired-unit graph modulo 3p contains this eigenvalue. |
| 02 · Stability | [Change the five edge weights](https://torus.riemannlab.com/share/pentagon-weights.html) | [Six statements](research/pentagon-stability) quantify how close the weights must be to uniform and give a family with quadratic gap loss. |
| 03 · Fourier stability | [Measure the second harmonic](research/cycle-fourier) | [Nine statements](research/cycle-fourier/VERIFICATION.md) characterize the optimal weights on every cycle and sharpen the pentagon bound. |
| 04 · Quadratic loss | [Vary the first harmonic](research/cycle-wave) | [Six statements](research/cycle-wave/VERIFICATION.md) bound the loss and prove a 4.7% root mean square threshold for a near-optimal pentagon. |
| 05 · Reordering | [Compare identical sets of weights](research/cycle-order/pentagon-order.svg) | [Five statements](research/cycle-order/VERIFICATION.md) quantify the effect of edge order on odd cycles, including a 125-fold pentagon example. |
| 06 · Coupled pentagons | [See the matching modes](research/coupled-stability/coupled-pentagons.svg) | [Fifteen statements](research/coupled-stability/VERIFICATION.md) determine the sharp two-ring bound and give exact tests for uncertainty in a comparison matrix. |

[Research program and evidence](docs/PENTAGON-PROGRAM.md) · [Earlier verification records](docs/VERIFICATION-INDEX.md) · [Registered square tensor result](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-20-000153&version=1)

**Study 06** connects two pentagons. For unit weights, increasing the coupling b reduces the best lower bound by exactly b. [Read the proof outline](research/coupled-stability) or [test a matrix with exact arithmetic](research/coupled-stability/VERIFICATION.md#try-a-matrix).

### Reproduce a result

Run `python3 -I research/pentagon-spectrum/check_golden_paths.py 10000` and `python3 -I research/pentagon-stability/check_weights.py` from this repository. With NumPy installed, run `python3 -I research/cycle-order/check_cycles.py` for the three cycle studies. Use the pinned standalone projects for the Lean proofs. Each study links its statements, methods and scope. The scope of each receipt is limited to its listed files and revision. The [full-corpus audit](https://github.com/primaryhosting/brockian-mathematics/actions/runs/50062635877) is a separate check.

### Riemann Lab · Operator theory

[The zero-indexed operator](research/rh-converse) gives a conditional converse to the Brockian criterion. Its difference from the adjoint measures twice the horizontal displacement of each zero from the critical line. The model uses the zeros as input. The research module is outside the verified core, and the construction supplies no proof of RH.

### QuantumProof · Mathematical verification

[Compare a proof file](https://torus.riemannlab.com/share/verification.html) in your browser or [run Proofcheck](tools/proofcheck) offline. The tool flags changes from an approved snapshot. The [pilot](tools/proofcheck/PILOT.md) takes one precise claim through formalization, independent checking and a reproducible release.

## Congruent numbers and minimum denominators

**How large must the denominator of a rational right triangle be?** Given any positive integer K and any bound N, each of the classes 5, 6 and 7 modulo 8 contains a squarefree area above N with both Tunnell counts zero and a least common denominator above N divisible by K. The proof uses Dirichlet’s theorem and a sharp inequality for each prime factor of the area. For positive counts, 41 and 65 have the same counts and residue modulo 24, yet minima 60 and 6.

The [18-statement Lean project](palomar/congruent-numbers) passed the [automated preflight](palomar/congruent-numbers/VERIFICATION.md). The [companion](research/triangle-heights) independently checks 17,217 triangle certificates. Separate programs agree on the counts for all 607,926 positive squarefree inputs through one million. The finite converse is proved through 200. These results are separate from the verified-core register.

[Illustrated note](research/triangle-heights/Riemann_Lab_Triangle_Heights.pdf) · [Interactive lab](https://torus.riemannlab.com/labs/congruent-numbers) · [Checked source](https://github.com/primaryhosting/brockian-mathematics/tree/1a529455609e9211bb97a3993c876329ecf8b595) · [Exact examples](research/triangle-heights/ExactExamples.lean)

## Sieve geometry and finite-field counting

Three standalone Lean 4.36.0 projects include their exact source commits, mechanical preflight reports and reproducible experiments. These projects are separate from the verified-core register.

| Project | What the comparison checks | Evidence and experiment |
| --- | --- | --- |
| [Exact multiplicities](palomar/sieve-multiplicities) | Nine statements give the characteristic polynomial, every real multiplicity and the decomposition into copies of the graph at the radical. | [Verification](palomar/sieve-multiplicities/VERIFICATION.md) · [Illustrated note](palomar/sieve-multiplicities/Riemann_Lab_Exact_Multiplicities.pdf) |
| [Sieve spectrum](palomar/sieve-spectrum) | Nine statements classify the distinct real eigenvalues of the twin-residue graph for every positive multiple of 15, including repeated prime factors. | [Verification](palomar/sieve-spectrum/VERIFICATION.md) · [Explore six moduli](https://torus.riemannlab.com/labs/sieve-spectrum) |
| [Frobenius fixed points](palomar/frobenius-fibers) | Thirteen statements relate ordered fixed tuples, including repeated roots, to the polynomial von Mangoldt weight and its sums over residue classes. | [Verification](palomar/frobenius-fibers/VERIFICATION.md) · [Explore nine quadratics](https://torus.riemannlab.com/labs/frobenius-fibers) |

The [lifting argument](palomar/sieve-spectrum/LIFTING.md) now has a [Lean proof](palomar/sieve-multiplicities/Solution.lean). At modulus 735 the graph consists of seven copies of the graph at 105. The [interactive lab](https://torus.riemannlab.com/labs/sieve-spectrum) compares the prime products with direct counts. These finite results make no claim about the infinitude of twin primes.

## Square tensors and grouped powers

[Explore the reproducible Lean project](palomar/square-powers) or read [Six labels from two copies](palomar/square-powers/Riemann_Lab_Six_Labels.pdf). The seven checked statements concern fixed-size local maps, operator norm bounds and a six-label construction. The paper’s upper bound for arbitrary rectangular maps and its sharp distance argument remain outside the formal proof. The project has a separate Lean 4.36.0 toolchain and does not change the verified-core register.

## Multi-domain problem attack pipeline

The same process (intake → triage → decompose → attack → verify → **derived register** → publish)
is generalized beyond Brockian Lean for:

- **Erdős problems** ([erdosproblems.com](https://www.erdosproblems.com/))
- **SAIR distillation challenges** (equational theories cheat sheets ≤10KB)
- **SAIR.foundation** program tracking
- **Mathematics, physics, CS, quantum** open problems

See [`pipeline/README.md`](pipeline/README.md) and the design spec
[`docs/superpowers/specs/2026-08-02-problem-attack-pipeline.md`](docs/superpowers/specs/2026-08-02-problem-attack-pipeline.md).

```bash
python3 -m pipeline.scripts.seed_catalog
python3 -m pipeline.scripts.pipeline_cli queue
python3 -m pipeline.scripts.pipeline_cli ledger
```

## The verification discipline

Each declaration carries exactly one *register*, derived mechanically — never hand-asserted:

| Register | Meaning | Gate |
|----------|---------|------|
| **PROVED** | sorry-free, axiom footprint ⊆ {propext, Classical.choice, Quot.sound} and no native_decide (as reported by AXLE), and independently re-checked by AXLE at lean-4.32.2 including statement fidelity | AXLE re-check passes; local from-source `lake build` reproduced for the RH slice (`lake_build: 'reproduced'`), still `'pending'` elsewhere |
| **COMPUTATION** | finite `decide` / `native_decide` checks | recorded as computation, never PROVED |
| **CONDITIONAL** | depends on a named hypothesis; records its rung (classical / literature / open) | never counted as unconditional evidence |
| **CONJECTURE** | a named `def` / Prop container | never typed as a theorem |

The register lives in a machine-generated registry (`registry/theorems.json`, rendered in
[`REGISTRY.md`](REGISTRY.md)) that the forthcoming paper and website both consume as the
single source of truth. A theorem cannot be labelled PROVED unless the build and an
independent third-party check both agree.

### Verification legs

A **PROVED** theorem is *intended* to pass three independent legs:

1. **local `lake build`** on the pinned toolchain,
2. **local `#print axioms`** — only the three standard axioms,
3. **AXLE** ([axle.axiommath.ai](https://axle.axiommath.ai)) — an *independent* cloud
   Lean 4 + Mathlib prover that re-checks the proof at a named environment (`lean-4.32.2`),
   including statement fidelity.

Of these three legs, the AXLE cloud re-check has run across the corpus (legs 2 and 3), and
leg 1 (a local from-source `lake build`) has now been **reproduced for the RH obligation
slice** — see below. That re-check also reports the axiom footprint (leg 2 — only the three
standard axioms, no `native_decide`) and statement fidelity, so legs 2 and 3 are covered by
AXLE.

**Leg 1 — local from-source `lake build`.** Reproduced for the RH slice
(`Brockian.XiFunctionalEquation`, `RiemannScaffold`, `RiemannXiSymmetry`,
`RiemannXiFunctionalEquation` — 58 declarations) by the CI job
[`rh-slice-reproduce`](.github/workflows/rh-slice-reproduce.yml), which does a real
`lake build` of exactly those modules on the pinned toolchain and fails closed if the build
breaks; the receipt is `provenance/lake-build-receipts/rh-slice.json` and the registry marks
those entries `lake_build: 'reproduced'`. **Every other declaration remains
`lake_build: 'pending'`** — a full-corpus local build has unrelated breaks
(`ConfiningSpectralShape`, `Weyl*`) and is tracked separately.

Per-declaration attestations live in `registry/attestations/` — all root-imported modules are
independently AXLE-attested at `lean-4.32.2`.

> **Environment note (two independent environments).** AXLE independently verifies at
> `lean-4.32.2` (leg 3); the local `lake build` reproduction (leg 1) runs on the repo's pinned
> `lean-toolchain` (`v4.32.0`) with its Mathlib cache. For the RH slice, the proofs are thus
> reproduced from source in one environment **and** independently re-checked in another — the
> two are disclosed explicitly rather than conflated. Aligning both to a single pinned 4.32.2
> environment corpus-wide is a separate, tracked effort
> (`docs/superpowers/specs/2026-09-18-reproducibility-rh-slice-design.md`). See
> [`docs/attestation-gap-exposition.md`](docs/attestation-gap-exposition.md) for why a
> toolchain move can flip an *attestation* without touching a *proof*.

Change history for verification-posture wording and gate semantics: [`docs/CHANGELOG-2026-08-17.md`](docs/CHANGELOG-2026-08-17.md)

### Verification tooling — one engine, one gate

The machinery that verifies proofs and decides registers is consolidated in a single
`engine/` package (the single source of truth; the harvest scripts and `scripts/attest.py`
delegate to it):

- **`engine.verify`** — the one AXLE verification core: canonical `normalize` / content
  hashing, fully-qualified `#print axioms` targeting, and the strict axiom-audit verdict
  (pinned to `lean-4.32.2`).
- **`engine.register`** — the one derived-register gate (the PROVED definition + the
  allowed-axiom set), a pure function of build facts + the AXLE verdict.
- **`engine.audit`** — the one honesty gate, run as a single `--strict` surface over four
  checks: registry consistency, the overclaim/self-consistency firewall, the no-theater
  lint, and a local attestation↔source integrity check. The registry hop is gated on it.

Run the entire honesty gate — `engine.audit --strict`, registry freshness, and the full
test suite — with one command:

```bash
scripts/verify.sh
```

## Verified so far

See [`REGISTRY.md`](REGISTRY.md) for the live list. Current PROVED headline results:

- **The q−ν admissibility law** (`Brockian.Admissibility`): over `ZMod q`, exactly `q − 2`
  start residues are admissible for a nonzero gap; corollaries give **1** residue mod 3
  (the twin-prime constraint) and **3** mod 5 (the Brockian case).
- **The Goldbach local-covariance kernel** (`Brockian.GoldbachComb`): the exact local count
  `g_p(c) = p − 2 + [c=0]`, its centered spike, and the two-case covariance theorem, for
  every prime `p`. The transfer to the global Goldbach residual is a **named conjecture**,
  not a claim.

## Honesty commitments (non-negotiable, from the intake ledger)

- **Nothing is faked to get a green build**: no `sorry`/`admit`, no `maxHeartbeats`
  inflation to hide a hang, no axiom added to force a close, no `native_decide` smuggled
  into a PROVED theorem.
- **Open problems stay open**: the unbounded Hamiltonian (Gate 1), the Riemann Hypothesis,
  and the Goldbach transfer are honestly marked open — their scaffolding is formalized, their
  open cores are not pretended shut.
- **Excluded work is documented**: declarations rejected during the audit (definitional
  theater, ℝ-mod collapse, Nat-division exponent traps, ex-falso conditionals, overtitling,
  …) are listed with their failure mode, not silently dropped.
- **Provers are never trusted on their own word**: the independent gates run on every
  generated proof, because a self-reported success can smuggle a disguised `sorry`.

## Environment

- **Lean** `leanprover/lean4:v4.32.0`, **Mathlib** `v4.32.0`.
- **Proof generation / porting**: [Aristotle](https://aristotle.harmonic.fun) (Harmonic) and
  hand-porting, raced per target.
- **Independent verification**: [AXLE](https://axle.axiommath.ai) (Axiom Lean Engine).

## Building

```bash
lake exe cache get   # prebuilt Mathlib oleans
lake build
```

## New Era Mathematics

Charter: [`docs/NEW-ERA.md`](docs/NEW-ERA.md) · Gallery: [`observatory/era.html`](observatory/era.html)

## Observatory (public claim surface)

Book claim IDs (Curved Number Line margins, e.g. `GC-1`, `BM-MAP-001`) map to Lean
declarations via a hand-authored table; **badges are derived** from the registry
and never hand-painted.

```bash
python3 scripts/gen_registry.py      # registry/theorems.json from AXLE attestations
python3 scripts/gen_claims.py        # observatory/claims.yaml + claims.json
python3 scripts/gen_observatory.py   # observatory/index.html
open observatory/index.html          # or any static file server
open observatory/era.html            # New Era gallery (charter surface)
```

| Path | Role |
|------|------|
| `observatory/claim_map.yaml` | claim ID → Lean names (edited by hand) |
| `observatory/claims.yaml` | generated claims + full declaration dump |
| `observatory/index.html` | static page: badge, book ref, declarations, AXLE |

## Layout

```
Brockian/            the verified theme modules (one mathematical theme each)
engine/              the single verification machinery: verify + register + audit
registry/            theorems.json (generated) + per-module AXLE attestations
observatory/         public claim surface (map + generated claims + HTML)
provenance/          verdicts.yaml — hand-authored verdicts + provenance (audited)
scripts/             attest.py, gen_registry.py, verify.sh (one-command gate), …
Archive/             retired inputs (old catalog), kept for reference, not built
docs/superpowers/    the design spec and implementation plan
```

## License

MIT License. Copyright 2026 Christopher Brock.

## Acknowledgments

Independent verification by [AXLE](https://axle.axiommath.ai) (Axiom) and
[Aristotle](https://aristotle.harmonic.fun) (Harmonic). Built on
[Mathlib](https://github.com/leanprover-community/mathlib4).
