# The same five weights can lose 125 times as much spectral gap

**Riemann Lab · Pentagonal spectral geometry · Study 05**  
Christopher Brock, responsible maintainer. AI-assisted mathematics and formalization.

Put five weights on the edges of a pentagon. Every weight is within one tenth of one percent of one and their mean is exactly one. Reorder them by taking indices **0, 2, 4, 1, 3**. For the explicit weights below, the loss from the optimal spectral gap increases by a factor of at least **125**. The gaps themselves remain positive and close to optimal.

The factor can be made arbitrarily large on every fixed odd cycle with at least five vertices, even if every weight must lie in an arbitrarily small interval about one.

## Model

Number vertices modulo $n$ and label the edge joining $i$ to $i+1$ by $i$. For real weights of mean one, let $\gamma(w)$ be the supremum of the numbers $g$ such that

$$
\sum_i w_i(x_i-x_{i+1})^2\ge g\sum_i x_i^2
\quad\text{for every real vector }x\text{ with }\sum_i x_i=0.
$$

For the positive weights here this is the second eigenvalue of the weighted graph Laplacian. Set $L=2-2\cos(2\pi/n)$, the unit-weight value, and write $D(w)=L-\gamma(w)$. These are absolute differences from a common baseline. Their ratio is unchanged if we normalize both by $L$.

## A pair of orderings

Fix an odd $n\ge5$ and $0<t\le1/4$. Take

$$
w_i=1+t\cos(2\pi i/n),\qquad \sigma(i)=2i\bmod n,\qquad v_i=w_{\sigma(i)}.
$$

The map $\sigma$ permutes edges because $n$ is odd. The two arrangements have identical weights with identical multiplicities. The unweighted cycle stays fixed. We change which edges carry those weights.

Both gaps lie strictly between zero and $L$. The precise comparison is

$$
\frac{1}{8t}\le\frac{D(v)}{D(w)}\le\frac{5}{t}.
$$

On five edges with $t=1/1000$, the lower bound is $125$. Both losses are strictly positive. This is an existence statement for a specific profile and ordering.

More generally, prescribe any factor $K>0$ and tolerance $\delta>0$. Choose $t=\min(1/4,\delta/2,1/(16K))$. Then all weights are positive, $|w_i-1|<\delta$, and $D(v)>K D(w)$. As the amplitude shrinks, both absolute losses go to zero. A weight histogram alone cannot control the loss to within a fixed multiplicative factor.

## Proof

The supremum of admissible bounds is admissible whenever the set is nonempty. The uniform upper bound makes it bounded above. For each test vector of positive squared norm the Rayleigh quotient is an upper bound for that set. A zero-norm vector is handled separately.

The calculation uses two estimates proved inside this source. For the first cosine, projecting onto the first two real Fourier modes and controlling the orthogonal remainder gives a quadratic upper bound on loss. An inverse stability estimate supplies the other direction. For the second cosine, the determinant of the energy restricted to that first mode pair detects a linear loss, and comparison with the minimum weight bounds it above. Thus

$$
t^2/5\le D(w)/L\le4t^2,\qquad
t/2\le D(v)/L\le t.
$$

The double-angle identity and the permutation link the two estimates. Dividing the bounds gives the claimed interval. Lean uses cross multiplication and proves positivity explicitly.

## Formal scope

| Selected result in CycleOrder | What it certifies |
| --- | --- |
| gap_spec | The supremum is admissible and maximal under the stated nonemptiness and normalization assumptions. |
| permute_wave | Doubling gives a permutation and maps the first profile to the second on odd cycles. |
| loss_comparison | The two gaps are positive, both losses are positive and the ratio satisfies both bounds. |
| unbounded_reordering | Every prescribed factor and positive tolerance can be realized on each fixed odd cycle of size at least five. |
| pentagon_125 | An explicit rational amplitude gives the factor 125 on five edges. |

The self-contained proof reuses the arguments from [Study 03](https://github.com/primaryhosting/brockian-mathematics/tree/49eeb4316ecf0147f542c6c2f6ca159762e2dde1) and [Study 04](https://github.com/primaryhosting/brockian-mathematics/tree/f289b18ee7fb040fc9cf4cb6758805d498e87f51). Only the five results above are selected in this study. No assertion of optimal constants or priority is made.

With the pinned Lean toolchain and Mathlib, run the following from the standalone source root.

~~~sh
lake exe cache get
lake build Challenge Solution
lake comparator --config=cycle-order.comparator.json
~~~

Challenge contains statement placeholders. Solution supplies all proofs. Christopher Brock directed the program. OpenAI Codex agents developed the arguments, proofs and exposition.
