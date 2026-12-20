# Counting ordered Frobenius fixed points with repeated roots

For a finite field of size q and any positive degree m, count the ordered m-tuples of roots of a given monic polynomial that are fixed by a one-step cyclic shift composed with the q-power Frobenius. The count is the degree of P if the polynomial is a positive power of the monic irreducible P. In every other case the count is zero. This is the polynomial von Mangoldt weight Λ. Summing over any residue class gives two different descriptions of the same integer, one by counting ordered tuples and the other by differentiating a finite sum of products.

## Why multiplicity matters

Over the field with three elements, T² has one fixed tuple, (0,0). Insisting that the two coordinates be distinct would give zero. By contrast T(T−1) has two distinct roots but neither ordering of its roots is fixed by the twist. The irreducible T²+1 contributes two fixed tuples. The weight records the number of distinct choices for the first coordinate, even when the orbit then has to repeat.

This is the arithmetic step in the proof of Proposition 1 in [Jared Duker Lichtman, *A short proof of the twin prime and Goldbach conjectures over F_q[T]*, version 1, pp. 2–3](https://hexagonmath.org/pdf/2612.01398v1). The work gives researchers formalizing finite-field prime sums an explicit finite set of fixed points, proves it finite even in an algebraically closed ambient field, and relates its cardinality to an independently defined sum over a congruence class. The repeated-root cases matter on the diagonals of the ordered-root cover. This arithmetic component can be used separately from geometric trace estimates.

## What the comparison checks

[Challenge.lean](Challenge.lean) specifies 13 statements in the RiemannLab namespace. Its deliberate proof holes are the statements for Comparator. [Solution.lean](Solution.lean) contains all the proofs. The definitions in the challenge use only Mathlib and Lean.

| Declarations | Meaning |
| --- | --- |
| `frobenius_orbit_product` | The full product over the extension degree repeats the minimal polynomial by the quotient of the extension degree and the minimal degree. |
| `seedLambda_power`, `seedLambda_other` | The chosen irreducible gives the correct weight on powers. Outside that support the weight vanishes. |
| `minpolyPowerFiber_card` | In an extension of degree m, the elements producing a prescribed orbit polynomial of degree m are counted by Λ. |
| `mem_monicList`, `sum_seedLambda` | The finite list contains exactly the monics of the requested degree. Their total weight at positive degree m is q^m. |
| `right_rotation_cycle` | The index permutation has a single orbit, including at length one. |
| `mem_distinctPrimes`, `eval_derivative_distinctPrimes` | For nonzero F the product uses each monic irreducible divisor once. For monic F the derivative of ∏(1−X^deg P) at one is −Λ(F), including F = 1. |
| `mem_residueMonics` | Membership means monic of the specified degree and g dividing F−a. |
| `geometricFixedFiber_card` | Over an algebraically closed extension, the actual fixed tuples form a finite set of size Λ(F). |
| `residueFixedPoints_card`, `residueFixedPoints_derivative` | Counting the disjoint union over a residue class gives its Λ-sum. The derivative at one of the sum of the finite products gives the negative of that count. |

The seed-to-tuple map sends x to its successive q-power conjugates. The closing condition places x in the degree-m field. Orbit–stabilizer gives the repeated exponent. The derivative argument is independent of the tuple construction. With two distinct irreducibles at least two factors vanish at one. With just one factor its derivative supplies the negative degree.

## Conventions and limits

Here m = n+1 in the tuple statements, and K may itself be an extension field. The map on coordinates is the q-power map followed by right rotation. The source uses geometric Frobenius on cohomology. We count points only, with a fixed rotation direction. The ambient field Ω is any algebraically closed extension of K. A degree-m nonmonic polynomial has no such tuples and weight zero. The residue condition permits nonunits, nonsquarefree moduli, constant moduli and g = 0, where divisibility means equality. These broader exact counting identities do not extend the analytic estimate to those cases.

No identification with compactly supported cohomology, boundary comparison, Betti estimate, power saving, or twin-prime or Goldbach theorem is claimed. The distinct factors and the degree weight are classical. We claim no priority for the underlying mathematics. [Sawin and Shusterman](https://doi.org/10.4007/annals.2022.196.2.1) supply the earlier function-field context. We inspected the [parallel Lean companion](https://github.com/primitiveprime/TwinGoldFqt/pull/1) at [175eeb3](https://github.com/patrickdugan/TwinGoldFqt/tree/175eeb38662f17491070096661685bae0e5b34f4), including its trace interfaces. This implementation uses Mathlib directly and has no dependency on that project. Compatibility with its interfaces has not been proved.

## Replay

Use the pinned Lean 4.36.0 toolchain and Mathlib manifest.

```sh
lake exe cache get
lake build
python3 audit.py
python3 root_trace_benchmark.py
```

The offline audit checks statement and source consistency. The final command regenerates [the finite regression data](root_trace_results.json). It checks 1,744 polynomials and 1,604 linear-modulus residue totals across 12 configurations. The distinct-coordinate variant misses 65 weights. These small fields test arithmetic identities only. The workflow pins Palomar's full mechanical preflight. Check the report for the exact revision used.

Christopher Brock directed this work and is its responsible maintainer. OpenAI Codex agents generated the formal proof development, arithmetic experiments and exposition, and checked the scope against the cited sources. The earlier standalone proof was checked with AXLE. This module-format version has its own verification workflow. No independent human peer review, author endorsement, or registry acceptance is claimed. MIT license.
