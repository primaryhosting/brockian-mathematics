# How the second harmonic controls the spectral gap of a weighted cycle

**Riemann Lab · Pentagonal spectral geometry · Study 03**  
Christopher Brock, responsible maintainer. AI-assisted mathematics and formalization.

Take a ring of five edges. Give each edge a weight that varies by a cosine with two periods around the ring. The first positive eigenvalue of the unit ring immediately loses at least half the relative amplitude, measured against the optimal value. The same estimate holds for every cycle of size at least three.

## Statement

Number the vertices modulo $n\ge3$. Edge $i$ joins $i$ to $i+1$ and has real weight $w_i$ with $\sum w_i=n$. Call $g$ admissible when

$$
\sum_i w_i(x_i-x_{i+1})^2\ge g\sum_i x_i^2
\quad\text{for all real }x\text{ with }\sum_i x_i=0.
$$

For nonnegative weights the largest admissible value is the second eigenvalue of the weighted graph Laplacian, counted with multiplicity. The inequalities below allow signed weights as well.

Put $\theta=2\pi/n$, $c=\cos\theta$, $L=2-2c$, $D=L-g$, $S=\sum_i(w_i-1)^2$ and $Z=\sum_i w_i\exp(2\mathrm i\theta i)$. Lean represents $Z$ by its two real coordinates.

Every admissible $g$ satisfies $g\le L$. The value $L$ is admissible exactly for unit weights. Quantitatively,

$$
L^2|Z|^2\le n^2D^2,
$$

$$
(1+c)(L^2S+nD^2)+2c^2L|Z|^2\le nD(2n-(n-1)g).
$$

On a pentagon $L=(5-\sqrt5)/2$. The second inequality becomes

$$
S+5(1-g/L)^2+\frac{4L-5}{5}|Z|^2
\le(20-8g)(L-g).
$$

The coefficient of $|Z|^2$ is positive. When this mode is present, it tightens the [earlier pentagon bound](https://github.com/primaryhosting/brockian-mathematics/tree/f70e583150bd8460dfe22ab22b26ebaa25a961c4).

## Why the frequency matters

For $w_i=1+t\cos(2\theta i)$ and $|t|\le1$ the weights are nonnegative with mean one. Writing $\gamma$ for the best admissible bound,

$$
|t|/2\le 1-\gamma/L\le |t|.
$$

The upper limit follows by comparing every weight with $1-|t|$. The lower limit follows from $|Z|\ge n|t|/2$. The cosine has squared mass $n/2$ except at $n=4$, where it alternates between $1$ and $-1$ and has mass $n$. At $|t|=0.01$ the relative loss is between 0.5% and 1%.

## Proof outline

Fourier expansion gives the unit-weight lower bound. Restrict the positive semidefinite energy minus $g$ times the squared norm to the first cosine and sine. Its trace gives the gap bound and its determinant controls the second harmonic.

Write $z_i=(\cos(\theta i),\sin(\theta i))$. For each $j$, pair the function $k\mapsto (z_j+z_{j-1})\cdot z_k$ with the centered point mass at $j$. The function has equal heights at $j-1$ and $j$, so the mixed form isolates $(1+c)(Lw_j-g)$. Apply Cauchy–Schwarz for this form and sum over $j$. The products of the diagonal forms retain a signed second-harmonic term. Moving that term to the left gives the second estimate. Setting $D=0$ forces $S=0$.

## Scope and reproduction

The nine selected results in namespace **CycleStudy** formalize these variational statements. The gap-loss interval is encoded by an admissible lower endpoint for the gap and a bound on every admissible value. No assumption of a simple eigenvalue is needed.

With the pinned toolchain and Mathlib, run the following from the standalone source root.

~~~sh
lake exe cache get
lake build Challenge Solution
lake comparator --config=cycle-fourier.comparator.json
~~~

Challenge contains statement placeholders. Solution supplies the proofs. For context on extremal graph weights see Steinerberger and Thomas, [Conformally rigid graphs](https://arxiv.org/abs/2402.11758). This study makes no priority claim. Christopher Brock directed the program. OpenAI Codex agents developed the arguments, proofs and exposition.
