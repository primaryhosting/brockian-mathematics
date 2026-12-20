# Verification record

The [full mechanical preflight](https://github.com/primaryhosting/brockian-mathematics/actions/runs/50639890012) passed for **9 targets** with Lean 4.36.0, Comparator, con-ron and NanoDa. The [machine-readable report](receipts/preflight.json) records the toolchain, source digests and the selected declarations.

The source for replay is [commit `15685ee6dd644d7bfc8e4a83d4c2e86a961f01dc`](https://github.com/primaryhosting/brockian-mathematics/tree/15685ee6dd644d7bfc8e4a83d4c2e86a961f01dc) of `primaryhosting/brockian-mathematics`. Its project and metadata paths use the root defaults. Its comparator path is `comparator.json`. Use that exact source commit for Palomar. The main-branch copy here includes the report for convenience.

Only [Challenge.lean](Challenge.lean) contains deliberate statement placeholders. The [proof file](Solution.lean) has no proof holes. The report's submission identifier labels a preflight run. It provides no evidence of editorial clearance or registry publication.

Lean reports an unused automatically included nonzero-modulus assumption on the helper theorem `Wheel.triple`. This is a style warning. All nine target proofs passed comparison. The extra [lifting note](LIFTING.md) and [path test](lift_check.py) appear only in this research folder and were outside the comparison.

[Open the interactive lab](https://torus.riemannlab.com/labs/sieve-spectrum) · [Read the mathematical account](README.md)
