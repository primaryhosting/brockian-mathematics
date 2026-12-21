# QuantumProof mathematical verification pilot

**One claim, one pinned release, one reproducible handoff.** For a research team or software group preparing to release a mathematical claim about a finite model or algorithm.

[Try the file comparison](https://torus.riemannlab.com/share/verification.html) · [Run Proofcheck offline](README.md) · [View an example research release](../../research/pentagon-spectrum)

## Define the question

Send a public source URL and revision, the proposed statement in plain language, one worked example, known limitations and the decision the result supports. Use [research@riemannlab.com](mailto:research@riemannlab.com?subject=Mathematical%20verification%20pilot) for an initial scope discussion. Keep private source material, customer data and credentials out of the initial message. Agree on access, permitted tools, confidentiality, cost and publication rights before work begins.

## Deliverables

| Stage | What the customer receives | Acceptance test |
| --- | --- | --- |
| Statement review | Exact assumptions and conclusion, edge cases and a list of exclusions | Both parties agree that the statement answers the intended question. |
| Formalization | Lean challenge, solution or a documented open obligation, dependency pins and declaration list | The solution must compile with the approved axioms and no placeholders before a proof is marked complete. |
| Reproduction | Independent checker output when supported, numerical checks where relevant and a clean-checkout recipe | An independent operator can repeat the result and identify a deliberately changed input. |
| Release | Report with revision, file hashes, proof status, limitations and a signed-off disclosure plan | Every public claim traces to an identified statement. Publication requires separate authorization. |

If a claim fails, provide the failing example or the narrowest known unresolved step. Report any revised theorem separately. An incomplete proof stays incomplete.

## What the tool covers

Proofcheck compares specific artifacts with a reviewed reference. It can detect drift in a proof, dependency manifest, metadata or receipt. Formal correctness requires a Lean replay. Correspondence to a business requirement requires domain review. A software implementation needs its own connection to the formal model. This pilot carries no guarantee of novelty, regulatory certification, product security or registry acceptance.

Measure time to reproduce, changed files detected, outstanding proof obligations and whether a second operator can reproduce the result without the author.
