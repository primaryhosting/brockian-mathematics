# Verification record

[Read the illustrated note](Riemann_Lab_Exact_Multiplicities.pdf) · [Explore the graph](https://torus.riemannlab.com/labs/sieve-spectrum) · [Inspect the machine-readable report](receipts/preflight.json)

The [full Palomar mechanical preflight](https://github.com/primaryhosting/brockian-mathematics/actions/runs/50642214632) passed for the [pinned source commit](https://github.com/primaryhosting/brockian-mathematics/tree/c296fd1975b1c9630d928a597b0822e6839d04ca) with Lean 4.36.0, Comparator, con-ron and NanoDa. The source is `primaryhosting/brockian-mathematics` at `c296fd1975b1c9630d928a597b0822e6839d04ca`. The comparator is `comparator.json` at the repository root of that commit. Use the default project and metadata paths.

The comparison covers nine targets in [Challenge.lean](Challenge.lean). The statement placeholders are deliberate. [Solution.lean](Solution.lean) contains all the proofs. Its 26 public theorems have axiom queries. The reported dependencies are among `propext`, `Classical.choice` and `Quot.sound`.

The report's submission identifier is a preflight label. A passing report is evidence of a mechanical check only. Editorial review and permanent registration are separate.

This directory includes the preflight report and an illustrated note in addition to the replay files. The [previous project](../sieve-spectrum) has its own proof and verification of the distinct-value classification.
