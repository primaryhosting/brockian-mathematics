# Study 06 verification record

**15 selected declarations passed the repository’s Palomar mechanical preflight.** Lean 4.36.0 checked the proofs and con-ron and NanoDa accepted the exported solution. The [saved report](receipts/preflight.json) records zero errors and zero warnings. This is a project-run check. A registry submission, editorial review and public registration are separate steps.

[Read the mathematical note](README.md) · [View the diagram](coupled-pentagons.svg) · [See all six studies](../../docs/PENTAGON-PROGRAM.md)

## Palomar input

| Field | Value |
| --- | --- |
| Repository | [primaryhosting/brockian-mathematics](https://github.com/primaryhosting/brockian-mathematics) |
| Standalone commit | [`c432137ebcf20c0bc2c7d6df54b1e43b2e70e047`](https://github.com/primaryhosting/brockian-mathematics/tree/c432137ebcf20c0bc2c7d6df54b1e43b2e70e047) |
| Comparator path | [`coupled-stability.comparator.json`](https://github.com/primaryhosting/brockian-mathematics/blob/c432137ebcf20c0bc2c7d6df54b1e43b2e70e047/coupled-stability.comparator.json) |
| Mechanical run | [50941318037](https://github.com/primaryhosting/brockian-mathematics/actions/runs/50941318037) |
| Pipeline | [`d066dabad07f`](https://github.com/PalomarRegistry/PalomarSubmission/tree/d066dabad07f4926a9cc6e51c0a69424d3305af0) |
| Responsible maintainer | Christopher Brock |

Use the standalone commit and named comparator together. The main branch keeps the files in this subdirectory, while the standalone commit puts the project at its root. The supplementary checker and diagram on the main branch sit outside the formal claim.

## Selected statements

All declaration names below are in the namespace `Coupled`. The [Challenge](Challenge.lean) fixes the definitions and statements. [Solution](Solution.lean) supplies the proofs. The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`.

| Declaration | Scope |
| --- | --- |
| `least_mode` | Variational lower bound and an attaining eigenvector for positive coupling |
| `entrywise_radius` | Exact symmetric perturbation radius for a prescribed spectral floor |
| `displacement` | Coordinatewise response bounds from two comparison inequalities |
| `energy` | Maximum quadratic gain and an optimizer |
| `five_tests` | Necessary and sufficient affine inequalities for all three strict limits on a box |
| `elimination` | Quantified residual penalty for approximate elimination of a negative block |
| `exact_elimination` | Sign of the correction for an exactly solved constraint |
| `paper_spectrum` | Determinant and strict spectral bracket |
| `paper_values` | Exact response coordinates and maximum quadratic gain |
| `paper_floor_radius` | Inclusive tolerance for a spectral floor of 0.31 |
| `paper_joint_radius` | Strict tolerance for the three response and energy limits together |
| `paper_bounds` | Unperturbed response and gain inequalities |
| `coupled_pentagons` | Two weighted rings with a norm-bounded interaction |
| `coupled_unit_sharp` | Exact unit-ring bound and attaining mode including zero coupling |
| `weighted_optimal` | Best uniform lower bound given separate edge floors and positive dot-product coupling |

The comparison numbers are from De Luca, Silverstein and Torroba, [arXiv:2612.30255v1](https://arxiv.org/abs/2612.30255v1), equations (5.25)–(5.29). We assume the displayed comparison data and treat the decimals as rational numbers. The proofs establish no physical assumptions, field solution or cosmological vacuum. The uncertainty intervals are mathematical extensions with the forces held fixed. No endorsement or mathematical priority is claimed. [Provenance and AI disclosure](formalization.yaml)

## Try a matrix

From this study directory with Python 3.9 or later, run the following. No external packages are needed.

```sh
python3 -I check_bounds.py
python3 -I test_compare.py
python3 -I compare.py --radius 0.00002
python3 -I compare.py --radius 0.00003
```

The first trial passes both guarantees. At 0.00003 the spectral floor still passes and the first displacement limit fails. That command intentionally exits with status 1. The exact cutoff for the simultaneous strict limits is 21841/734928000. The floor of 0.31 remains valid up to and including 641/778000.

Supply your own rational entries with the following syntax.

```sh
python3 -I compare.py --matrix 2 1/3 3 --force 1/4 1/5 --limits 1 1 1 --floor 1 --radius 1/20
```

The matrix arguments are a, b, c, meaning diagonal entries a and c and off-diagonal entries **−b**. Force arguments are j and k, and limits are p, q and h for the two displacements and gain. Each independent matrix coefficient may change by the same absolute radius d. A limit is strict. A spectral lower bound permits equality.

The [calculator](compare.py) evaluates the proved inequalities with rational arithmetic. Its JSON distinguishes an empty admissible range from a finite cutoff and reports which affine tests fail. Exit codes are 0 for both guarantees, 1 for a failed guarantee and 2 for invalid input. Its Python implementation is tested separately from Lean.

The [independent calculation](check_bounds.py) uses exact arithmetic, corner evaluations and an explicit pentagon vector. Its [output](experiments.txt) includes separate cutoffs for the two coordinates and the gain. The joint cutoff and spectral cutoff are directly selected Lean theorems.

## Replay the proof

From the isolated revision, with a compatible sandbox and pinned Lean and Mathlib, run

```sh
lake exe cache get
lake build Challenge Solution
lake comparator --config=coupled-stability.comparator.json
```

[Offline evidence check](../../tools/proofcheck/README.md#compare-the-coupled-system-study)
