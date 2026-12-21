# Study 1 · Verification record

**9 selected statements passed mechanical preflight.** This is a run of the public Palomar workflow on the author's repository. An official submission, editorial decision and registration are separate events. This file records mechanical evidence only.

[Research note](README.md) · [Challenge](Challenge.lean) · [Solution](Solution.lean) · [Comparator](comparator.json) · [Methods](formalization.yaml)

| Item | Evidence |
| --- | --- |
| Source | [`fd34e5c93692385fb30e3ada1ca879bfac2e49ff`](https://github.com/primaryhosting/brockian-mathematics/tree/fd34e5c93692385fb30e3ada1ca879bfac2e49ff) |
| Configuration | Project at the root, `comparator.json`, Lean 4.36.0 |
| Automated run | [GitHub Actions 50821490535](https://github.com/primaryhosting/brockian-mathematics/actions/runs/50821490535) |
| Report | [Unmodified mechanical receipt](receipts/preflight.json) |
| Checks | Lean comparator, con-ron and NanoDa. The two independent kernels returned accepted. |

## Reproduce the proof

```sh
git clone --depth 1 --branch palomar/pentagon-spectrum https://github.com/primaryhosting/brockian-mathematics.git pentagon-spectrum
cd pentagon-spectrum
git fetch --depth 1 origin fd34e5c93692385fb30e3ada1ca879bfac2e49ff
git checkout --detach fd34e5c93692385fb30e3ada1ca879bfac2e49ff
lake exe cache get
lake build Solution
```

The local build checks the solution. A full comparator run also checks the separate challenge and its provenance. The intentionally unfilled statements appear only in the challenge. The report records the permitted axioms. The checked source is the isolated revision above. The research folder on the main branch adds receipts and reproduction material.

## Independent test

A separate [AXLE run](receipts/axle.json) checked the same solution in Lean 4.36.0. The [graph enumeration](check_golden_paths.py) tests the two polynomial roots with integer arithmetic for every prime above five through 10,000. Among the 1,226 primes, 612 passed the occurrence test and 614 did not. [Expected output](experiments.txt). These calculations and the [interactive lab](https://torus.riemannlab.com/share/pentagon.html) are outside the formal statement list. No human review, novelty or endorsement is inferred.
