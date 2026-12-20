# Verification record

[Compared source commit](https://github.com/primaryhosting/brockian-mathematics/tree/1a529455609e9211bb97a3993c876329ecf8b595) · [GitHub Actions run](https://github.com/primaryhosting/brockian-mathematics/actions/runs/50653779032) · [Machine report](receipts/preflight.json) · [Local axiom queries](receipts/axioms.log)

On 20 December 2026 the Palomar submission workflow ran in full mode on the source branch. The report records a pass, 18 selected statements, no errors and no warnings. Both con-ron and nanoda accepted the export. This is an automated preflight. It does not establish registry acceptance, peer review or priority.

The release script checked that the reported commit and all 18 declaration names match the intended project and compared the SHA-256 digests for Challenge.lean, Solution.lean and comparator.json to the source files. The source project and its workflow are preserved at the linked commit. This copy omits the workflow and adds these records.

The challenge intentionally leaves proofs blank. Solution provides the proofs. The only permitted axioms are propext, Classical.choice and Quot.sound. The principal result is RiemannLab.Height.minimum_divisible. The separate RiemannLab.Height.realized_unbounded theorem includes a hypothesis about twice-prime areas. The principal result does not depend on that hypothesis.

The companion covers the data, exact large examples and independently compiled certificate batches. Those files lie outside the 18-statement comparison. [Companion and illustrated note](https://github.com/primaryhosting/brockian-mathematics/tree/main/research/triangle-heights)
