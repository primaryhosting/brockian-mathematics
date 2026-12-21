# Grouped powers of square tensors under local linear maps

**Riemann Lab · Christopher Brock · Lean 4.36.0**

Can four sites transform an edge-pair tensor into a pair of independent identity channels by processing many copies together? In the same dimensions we rule out even a limit to a diagonal with every diagonal entry nonzero. With smaller outputs we give a binary construction that preserves six joint labels from two copies.

The two conclusions measure different operations. Full-dimensional extraction fails even for arbitrary complex maps. The six-label example succeeds by discarding coordinates.

Read [the seven statements](Challenge.lean), [the proofs](Solution.lean) and the [production and review record](formalization.yaml). The examples and proofs use no additional site or auxiliary tensor.

## Why this comparison matters

For researchers studying tensor restriction and orbit closure, the local maps on a grouped power are substantially more general than a product of one-copy maps. A map on a single site can combine all its copies. A one-copy obstruction alone therefore does not exclude a grouped transformation. The proof below gives an invariant that multiplies across copies and survives these larger changes of basis. It also provides a quantitative estimate for an arbitrary invertible source satisfying a trace inequality.

[Tokuhiro Eto, *The Integers We Thought We Knew*](https://hexagonmath.org/pdf/2612.04265v1) describes the square example in Remark 7.14 (p. 35) and a one-copy binary obstruction in Remark C.14 (p. 62). We adapt that problem and use a partial transpose argument. We did not use the author's private Lean library. We make no priority claim and do not resolve the value of every geometric functional in Problem 7.13.

## Seven statements in the SquarePower namespace

### Closure in fixed dimensions

Let the finite alphabet have size q ≥ 2. Flatten the four sites into rows (a,b) and columns (c,d). Write S for the swap and P for ΩΩᵀ, where Ω is the sum of all basis pairs with equal labels. The sum of the two edge pairings is S + P. In n grouped copies, a label is a length-n word on the alphabet. Each matrix entry is the product of its n one-copy entries.

Each local matrix is an arbitrary complex square matrix of size qⁿ, possibly singular. Outputs have the form (A ⊗ B) K (C ⊗ D), where K is the grouped source. Closure means ordinary entrywise convergence over the complex numbers.

- **edge_copies** excludes every diagonal target with all diagonal entries nonzero from the closure of these outputs, for every positive n.
- **binary_copies** proves the corresponding statement for the basis-exchanged binary matrix W. This is the four-by-four identity with entries 2 at (00,11) and (11,00). The theorem addresses that explicit matrix directly.

### Distance bound

Let Γ interchange the second row and column indices. For invertible K set

$$
N(K)=\Gamma(K)\,\Gamma(K^{-1}),\qquad f(K)=\operatorname{tr}(N(K)^2).
$$

For any invertible output, the four local factors change N by similarity. The score f is continuous at invertible limits and multiplicative on grouped tensor powers. A full-support diagonal target has score equal to its matrix size. A single edge sum has score

$$
(q^2+q-1)^2 + \frac{q^2-1}{(q+1)^2}.
$$

In the binary case the one-copy scores are 76/3 for the source and 4 for a full diagonal. Two copies give 5776/9 and 16, respectively.

- **quantitative** applies to any invertible complex one-copy matrix on a nonempty alphabet of size q. Choose a real r ≥ 0 with r²q⁴ ≤ |f(K)|. For any n ≥ 0 and any allowed output Y from n grouped copies of K, the Euclidean operator norm satisfies the following bound.
  
$$
\lVert Y-I\rVert_{2\to2}\ \geq\ \frac{r^n-1}{r^n+1}.
$$

- **edge_gap** specializes this to q ≥ 2 and the edge sum with r = (q² + q − 1)/q².
- **binary_gap** specializes it to W with r = 5/4. At ten copies the lower bound is approximately 0.80607. It is a bound, with no assertion of equality.

For the key estimate, if the norm error δ is below 1 then Y is invertible. Cauchy–Schwarz bounds the absolute score by the product of the squared Frobenius norms of Y and its inverse. This gives an upper bound of q^(4n) times ((1 + δ)/(1 − δ))². Comparing the lower and upper bounds gives the stated inequality.

### Coordinate extraction

- **code_iff** takes any two indexed families of binary words of equal length n. Select the same Cartesian product of labels on the rows and columns of the grouped power of W. The result is the identity if and only if each ordered label pair has a distinct coordinatewise difference over the integers.
- **six_labels** applies this test at n = 2 to the following two families. Every cell contains a different ordered difference. Consequently the selected submatrix is the six-by-six identity.

| First word ∖ second word | 00 | 11 |
|---|---|---|
| 00 | (0, 0) | (−1, −1) |
| 01 | (0, 1) | (−1, 0) |
| 10 | (1, 0) | (0, −1) |

Complementing the second word turns differences into sums up to a fixed translation. This connects the construction with [uniquely decodable code pairs](https://arxiv.org/abs/2609.33625). The coordinate example is known in [short binary adder codes](https://www.gokhanmergen.com/agentic-information-theory/papers/zero-error-mac-adder.html). The formalization claims attainability. It does not claim optimality among general rectangular linear maps or their limits.

## Registered result

[Palomar entry PALOMAR-2026-12-20-000153, version 1](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-20-000153&version=1) covers the seven listed statements at the source revision below. The automated review and mechanical report are distinct from human peer review.

## Independent mechanical preflight

The [full Palomar workflow](https://github.com/primaryhosting/brockian-mathematics/actions/runs/50632640782) returned **pass** on 20 December 2026 with no errors or warnings. Lean's kernel, con-ron and NanoDa accepted the solution. The [unmodified JSON report](receipts/mechanical-report.json) names all seven statements and the hashes of the statement, solution and configuration files.

The workflow ran against [this isolated source snapshot](https://github.com/primaryhosting/brockian-mathematics/tree/8e8ff2106db93df5b23964208808a7af19cf9515) with its project at the repository root. Its Lean files match the files here. The report's request identifier is local to the preflight. Registration and editorial review are separate steps, and the report does not establish novelty or certify the paper's additional arguments.

## Reproduce the evidence

From this project's directory, use the pinned Lean toolchain and Mathlib version.

```sh
lake exe cache get
lake build Solution
lake build Challenge
python3 audit.py
python3 codes.py
python3 -m pip install sympy==1.14.0
python3 experiment.py
```

Challenge contains seven intentional holes. Solution is independent, has no holes and prints the axioms used by each of 55 declarations, including supporting lemmas. Do not import both modules into a single file. The Lean source is the substantive development.

[AXLE check](receipts/check.json) and [statement comparison](receipts/verify.json) are stored service responses. They report no failed declarations, errors or warnings. The axiom reports list only propext, Classical.choice and Quot.sound. The offline audit checks internal consistency, without authenticating the remote service or replaying a kernel. The [coordinate search](codes.txt) enumerates 65,259 ordered pairs of nonempty sets for lengths one through three. The [exact matrix examples](experiment.txt) independently illustrate the formulas. Neither computation substitutes for a proof.

Christopher Brock directed the research and maintains the project. Codex agents proposed extensions, developed proofs, wrote the Lean and Python sources, checked the exposition and prepared this text. No external human review or endorsement is claimed. See the [MIT license](LICENSE).
