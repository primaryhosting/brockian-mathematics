# Study 2 · Verification record

**6 selected statements passed mechanical preflight.** This is a run of the public Palomar workflow on the author's repository. An official submission, editorial decision and registration are separate events. This file records mechanical evidence only.

[Research note](README.md) · [Challenge](Challenge.lean) · [Solution](Solution.lean) · [Comparator](comparator.json) · [Methods](formalization.yaml)

| Item | Evidence |
| --- | --- |
| Source | [`c7d4a8fcaffc61c830437658ce75ca0dc4ed9626`](https://github.com/primaryhosting/brockian-mathematics/tree/c7d4a8fcaffc61c830437658ce75ca0dc4ed9626) |
| Configuration | Project at the root, `comparator.json`, Lean 4.36.0 |
| Automated run | [GitHub Actions 50823409825](https://github.com/primaryhosting/brockian-mathematics/actions/runs/50823409825) |
| Report | [Unmodified mechanical receipt](receipts/preflight.json) |
| Checks | Lean comparator, con-ron and NanoDa. The two independent kernels returned accepted. |

## Separate configuration for Palomar intake

This repository already has an unrelated registration at the default configuration path. To keep the projects separate, the [intake revision](https://github.com/primaryhosting/brockian-mathematics/tree/f70e583150bd8460dfe22ab22b26ebaa25a961c4) uses `pentagon-stability.comparator.json` at the repository root. The comparison file has the same contents under its new name.

[Second mechanical run](https://github.com/primaryhosting/brockian-mathematics/actions/runs/50825885983) · [Intake revision receipt](receipts/intake.json)

Compare the two records from the main repository root with

```sh
python3 -I tools/proofcheck/compare_runs.py research/pentagon-stability/receipts/preflight.json research/pentagon-stability/receipts/intake.json
```

Both runs are preflights on the author's repository. The workflow request IDs are local labels. Only a separate public registry entry establishes registration.

## Reproduce the proof

```sh
git clone --depth 1 --branch palomar/pentagon-stability https://github.com/primaryhosting/brockian-mathematics.git pentagon-stability
cd pentagon-stability
git fetch --depth 1 origin c7d4a8fcaffc61c830437658ce75ca0dc4ed9626
git checkout --detach c7d4a8fcaffc61c830437658ce75ca0dc4ed9626
lake exe cache get
lake build Solution
```

The local build checks the solution. A full comparator run also checks the separate challenge and its provenance. The intentionally unfilled statements appear only in the challenge. The report records the permitted axioms. The checked source is the isolated revision above. The research folder on the main branch adds receipts and reproduction material.

## Independent test

The [independent script](check_weights.py) bounds the second eigenvalue using integer principal minors after eliminating the mean. It checks all 1,001 half-unit weight assignments with sum five, including 455 disconnected cases. A further 101 parameter values test the quadratic comparison. The script accounts for the rational approximation error in the golden ratio. [Expected output](experiments.txt). These calculations and the [interactive lab](https://torus.riemannlab.com/share/pentagon-weights.html) are outside the formal statement list. No human review, novelty or endorsement is inferred.
