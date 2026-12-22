# Proofcheck

**Do these files still match the project that passed mechanical preflight?** Proofcheck compares a local directory with a previously reviewed snapshot and reports every missing or changed file. It runs offline with Python 3.9+ and the standard library. It never imports or executes the Lean project.

Use this check before citing a result, shipping a research demo, or handing a proof package to a partner. A match concerns the specified files only. Replaying the proofs, authenticating the receipts, checking mathematical novelty, and confirming current registration are separate tasks.

## Try the bundled example

Run from the root of [Brockian Mathematics](https://github.com/primaryhosting/brockian-mathematics).

```sh
python3 -I tools/proofcheck/proofcheck.py check .
python3 -I tools/proofcheck/proofcheck.py check . --format json > report.json
python3 -I tools/proofcheck/test_proofcheck.py
```

[The baseline](baseline.json) describes [five projects at a specific repository revision](https://github.com/primaryhosting/brockian-mathematics/tree/23235b25ca821cad3cb52fc9942ba945e3e453b5/palomar). The example covers 40 files and 56 selected statements. Only the square tensor project carries a [historical Palomar entry](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-20-000153&version=1), observed December 21, 2026. The other four projects have stored preflight reports. The projects’ isolated proof commits differ from the repository revision that collected them.

| Result | What to do |
| --- | --- |
| `matched` | Cite the exact revision. The saved report recorded accepted con-ron and NanoDa checks. |
| `changed` | Inspect the file diff, including line endings. New proof content needs its own replay. |
| `missing` | Restore the named file or investigate an incomplete export. |
| `failed` | Check the file type, path, baseline digest and receipt format. |

A failed project loses all evidence links and contributes zero statements. A project with several problems displays the most severe state and lists its file issues. JSON contains a per-file map. Exit codes are 0 for a match or successful candidate preparation, 1 for a comparison or input failure, and 2 for invalid CLI syntax.

## Onboard a different project

Copy this directory into a trusted tools checkout. Use a static, read-only folder containing the project you want to compare. For a single project at the root of that folder, run the following from the tools checkout.

```sh
python3 -I proofcheck.py prepare /path/to/project --project demo=. > candidate.json
```

For multiple projects, give their common root and repeat `--project`, for example `--project demo=studies/demo --project another=studies/another`. Each ID must be unique. Each relative directory must be distinct. Use simple ASCII directory names.

Each project directory needs these eight files.

- `Challenge.lean`, `Solution.lean` and either `comparator.json` or `ID.comparator.json` for the exact project ID
- `formalization.yaml`, `lean-toolchain`, `lake-manifest.json` and `lakefile.toml`
- Exactly one stored report at `receipts/preflight.json` or `receipts/mechanical-report.json`

The supported report format matches the [sample receipt](https://github.com/primaryhosting/brockian-mathematics/blob/23235b25ca821cad3cb52fc9942ba945e3e453b5/palomar/sieve-multiplicities/receipts/preflight.json). Proofcheck requires a passing report with no errors, one accepted attempt each from con-ron and NanoDa, matching file hashes, matching toolchain and comparator settings, and at least one selected theorem. Projects must use the fixed filenames above. Additional modules, scripts, definitions outside these files and the contents of third-party dependencies are outside the comparison. There is a 16 MiB limit per file.

**Review before trusting a snapshot.** Preparation prints an unreviewed digest on stderr. Independently confirm the receipt against its workflow, check the repository and source commit, compare selected statements and inspect the dependencies. Reviewers may include an HTTPS `lab_url`. Preparation never creates a `registration` field. Add that optional field only after confirming an official published record for the same repository and exact proof commit. The bundled example shows its format.

Store the final baseline and its reviewed SHA-256 digest separately from the files under test. Any edit, including adding a reviewed registration, changes the digest. For example, on a trusted machine obtain the final digest with `sha256sum candidate.json` and keep it in your release system. Use the trusted value for later comparisons.

```sh
python3 -I proofcheck.py check /path/to/project \
  --baseline /trusted/project.json --pin "$REVIEWED_SHA256" --format json
```

## Continuous integration and limits

Run trusted copies of the script and baseline against a staged checkout. For pull requests, keep the checker, workflow and baseline pin under review independently of the proposed files. A job that regenerates a baseline from every pull request and immediately approves it cannot detect replacement of both evidence and proof. A digest detects changes relative to a trusted input. Anyone able to replace the checker and pin can also change what passes.

The command rejects symbolic links below the chosen project root. Use a static checkout without untrusted concurrent writers. The checker cannot detect added files outside the manifest, establish that the current Git HEAD equals the proof commit, or detect a forged receipt an operator has already approved. Matching rows only link to historical records in the reviewed baseline. Preserve the old snapshot when preparing one for a newly verified release.
## Pentagon studies

The [additional reference](pentagons.json) covers 16 files across the two pentagon studies, with 15 selected statements. Here is a [sample JSON report](example-report.json). Use this command at the repository root.

```sh
python3 -I tools/proofcheck/proofcheck.py check . --baseline tools/proofcheck/pentagons.json --pin c22adaeb06bec39237ac66daad8ae8bbbf89fa84e7bb6063439c17dbe41a9a88
```

The [research evidence workflow](../../.github/workflows/proofcheck.yml) runs both comparisons and the independent finite experiments. It also checks proposed changes against the base branch when its snapshots exist. The workflow does not replay Lean. Retain the original proof directories when changing a proof and add a fresh version only after a new independent run.

[Scope a verification pilot](PILOT.md) · [Try a single-file check](https://torus.riemannlab.com/share/verification.html)

## Compare two runs after a configuration rename

A new repository revision can preserve every mathematical input. [Compare two saved reports](compare_runs.py) to check whether their stated input hashes, declaration lists, tools and dependencies agree. Each report must record acceptance by both independent checkers. The comparator filename may change, while its digest must stay identical.

```sh
python3 -I tools/proofcheck/compare_runs.py research/pentagon-spectrum/receipts/preflight.json research/pentagon-spectrum/receipts/intake.json
```

This comparison is scoped to fields present in the reports. It does not cover unrelated project files, signatures, receipt authenticity, the contents of unlisted imports or registry status. Review the source revision and official workflow independently. A nonzero exit code means the comparison failed or the inputs could not be validated.

## Compare the three cycle projects

The [cycle snapshot](cycles.json) covers 20 declarations in Studies 03–05. Each study uses a distinct comparator filename. Both supported names are derived from the command-line project ID or the pinned project ID. A report cannot choose a filesystem path. Preparation rejects competing configuration names.

```sh
python3 -I tools/proofcheck/proofcheck.py check . --baseline tools/proofcheck/cycles.json --pin 8794992a15dd57982897bad2f495731b853d8f9f951a6f9696145b1676359b57
```

A clean comparison covers 24 evidence files. [Study index and workflow links](../../docs/PENTAGON-PROGRAM.md)

## Compare the coupled-system study

The [Study 06 snapshot](coupled.json) covers 15 selected declarations and eight evidence files. It checks the named comparator against the preserved workflow report. The [supplementary calculator and tests](../../research/coupled-stability/VERIFICATION.md#try-a-matrix) run separately.

```sh
python3 -I tools/proofcheck/proofcheck.py check . --baseline tools/proofcheck/coupled.json --pin beefc06d3015b4daa562a53adaa88502e071e5694573206aa6dbb3a292a0618c
```
