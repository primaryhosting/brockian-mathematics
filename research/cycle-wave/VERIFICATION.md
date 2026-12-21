# Relative gap stability and quadratic perturbations on weighted cycles

**Mechanical preflight passed for 6 selected declarations.** The repository ran Palomar’s [pinned workflow](https://github.com/PalomarRegistry/PalomarSubmission/tree/3b141ab0924673aa660985e7c1b3ac51442e5663) on the isolated source commit. Lean 4.36.0 checked the proofs and both con-ron and NanoDa accepted the exported solution. The report lists zero errors and zero warnings.

This is a record of automated checks run by the project. Palomar submission, editorial review, registration and mathematical priority are separate questions.

## Source for Palomar

| Field | Value |
| --- | --- |
| Repository | [primaryhosting/brockian-mathematics](https://github.com/primaryhosting/brockian-mathematics) |
| Commit | [`f289b18ee7fb040fc9cf4cb6758805d498e87f51`](https://github.com/primaryhosting/brockian-mathematics/tree/f289b18ee7fb040fc9cf4cb6758805d498e87f51) |
| Comparator path | [`cycle-wave.comparator.json`](https://github.com/primaryhosting/brockian-mathematics/blob/f289b18ee7fb040fc9cf4cb6758805d498e87f51/cycle-wave.comparator.json) |
| Workflow | [Run 50880624592](https://github.com/primaryhosting/brockian-mathematics/actions/runs/50880624592) |
| Report | [Mechanical report](receipts/preflight.json) checked 2026-12-21T19:33:26Z |
| Responsible maintainer | Christopher Brock |

Use the exact commit and configuration together. On this branch the project lives in a subdirectory. The isolated revision has the files at its root.

## Scope of the check

- `CycleWave.bounded`
- `CycleWave.separation`
- `CycleWave.wave_data`
- `CycleWave.wave_quadratic`
- `CycleWave.capfree`
- `CycleWave.pentagon_rms`

[Challenge](Challenge.lean) contains the statements with proof placeholders. [Solution](Solution.lean) proves them. The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. No additional axioms or solution placeholders were used. [Formalization metadata](formalization.yaml) describes the AI assistance and sources.

[Mathematical note](README.md) · [Numerical results](../cycle-order/experiments.txt) · [Reproduction script](../cycle-order/check_cycles.py) · [Program index](../../docs/PENTAGON-PROGRAM.md)

## Reproduce

From a checkout of the isolated revision, with the pinned Lean toolchain and a supported sandbox, run

```sh
lake exe cache get
lake build Challenge Solution
lake comparator --config=cycle-wave.comparator.json
```

The archived report records the workflow’s additional independent checker runs. The numerical script examines 22,620 assignments including rotations and 70 further pairs of edge orderings. It uses floating-point eigensolvers. The Lean statements do not depend on those calculations.
