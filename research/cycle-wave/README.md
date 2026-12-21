# How close are the weights of a nearly optimal cycle to uniform?

**Riemann Lab · Pentagonal spectral geometry · Study 04**  
Christopher Brock, responsible maintainer. AI-assisted mathematics and formalization.

A five-cycle retains at least 99.9% of the optimal spectral gap. How much can its edge weights vary? The root mean square deviation from one is strictly below **4.7%** when the weights average one. This controls an average across edges. It does not impose a 4.7% limit on every edge.

## Statement

Number the vertices modulo $n\ge3$. Give edge $(i,i+1)$ real weight $w_i$ with $\sum w_i=n$. Put $\theta=2\pi/n$, $L=2-2\cos\theta$ and $R=\sqrt{\sum_i(w_i-1)^2/n}$. A number $g$ is admissible if

$$
\sum_i w_i(x_i-x_{i+1})^2\ge g\sum_i x_i^2
\quad\text{whenever }\sum_i x_i=0.
$$

For nonnegative weights the largest admissible value $\gamma$ is the second Laplacian eigenvalue with multiplicity. The unit weights attain $L$. For any admissible $g\ge0$ and any upper bound $W$ on the weights,

$$
R^2\le2W(1-g/L).
$$

The coefficient is independent of the size of the cycle when $W$ is fixed. Even without an external bound on individual edges, $g\ge(1-\varepsilon)L$ with $\varepsilon\le1$ implies

$$
R\le\sqrt{n-1}\,\varepsilon+\sqrt{(n-1)\varepsilon^2+2\varepsilon}.
$$

The pentagon assertion follows with $n=5$ and $\varepsilon=1/1000$. The strict rational threshold is a separate selected Lean theorem.

## A family showing the order

For $n\ge4$ and $|t|\le1/4$, let $w_i=1+t\cos(\theta i)$. The weights lie between $3/4$ and $5/4$, have mean one and satisfy $R^2=t^2/2$. Then

$$
t^2/5\le1-\gamma/L\le4t^2 .
$$

At a 1% amplitude this places the relative gap loss between 0.002% and 0.04%. The family also shows why a square root appears in the bound for $R$. As $t$ tends to zero, the gap loss is of quadratic order while $R$ is of linear order. The numerical constants need not be optimal.

## Proof outline

For a first harmonic $x$, center the sequence $(w_i-1)(x_i-x_{i+1})$ by subtracting its mean. It now integrates around the cycle to the differences of a mean-zero function $y$. Apply the gap inequality to $Wx-y$. Combine the cosine and sine estimates using the orthogonality of the edge coordinates. This bounds $R^2$ by $2W(1-g/L)$. The mean-one constraint gives $\max_i w_i\le1+\sqrt{n-1}R$. Solving the resulting quadratic removes the weight cap.

For the wave family, split each mean-zero test vector into its first cosine and sine projection and the orthogonal remainder. The latter has unit-weight energy at least $2L$ times its squared norm. On the projection the linear perturbation cancels because the first and third harmonics sum to zero for $n\ge4$. A pointwise square completion controls the mixed term. Apply the inverse estimate with $W=5/4$ for the opposite bound.

## Scope and reproduction

The six selected statements in namespace **CycleWave** use admissible Rayleigh bounds. The two-sided interval gives one admissible value and an upper bound on every admissible value. The [earlier five-cycle study](https://github.com/primaryhosting/brockian-mathematics/tree/f70e583150bd8460dfe22ab22b26ebaa25a961c4) motivated the estimates.

With the pinned toolchain and Mathlib, run the following from the standalone source root.

~~~sh
lake exe cache get
lake build Challenge Solution
lake comparator --config=cycle-wave.comparator.json
~~~

Challenge contains statement placeholders. Solution supplies the proofs. For background on extremal graph weights see Steinerberger and Thomas, [Conformally rigid graphs](https://arxiv.org/abs/2402.11758). This study makes no priority claim. Christopher Brock directed the program. OpenAI Codex agents developed the arguments, proofs and exposition.
