# How much uncertainty can a coupled system tolerate?

**Riemann Lab · Pentagonal spectral geometry · Study 06**  
Christopher Brock, responsible maintainer. AI-assisted mathematics and Lean formalization.

Two pentagons can each resist deformation while a coupling between them weakens the pair. We determine the best lower bound when each ring has its own minimum edge weight. The same two-variable calculation lets us ask how far the entries of a comparison matrix can move before a numerical guarantee fails.

In the worked example, the first displacement limit fails while a positive spectral margin remains. This matters when a calculation needs to control both curvature and the size of the response.

## 1. The sharp bound for two pentagons

Write $L=(5-\sqrt5)/2$. Each ring has five vertices with cyclic indexing. For vectors $x,y$ whose coordinates sum to zero **on each ring separately**, let

$$
E_w(x)=\sum_{i=0}^4 w_i(x_i-x_{i+1})^2,\qquad
H(x,y)=E_w(x)+E_z(y)-2b\langle x,y\rangle .
$$

Assume $w_i\ge u\ge0$, $z_i\ge v\ge0$ and $b>0$. For every such pair of weight profiles,

$$
H(x,y)\ge \lambda_*(\|x\|^2+\|y\|^2),\qquad
\lambda_*=\frac{L(u+v)-\sqrt{L^2(u-v)^2+4b^2}}{2}.
$$

**This is the best bound given only the two weight floors and the coupling.** Equality holds at the constant profiles $w_i=u$, $z_i=v$ for a nonzero pair of vectors. Individual nonconstant profiles can have a higher minimum. A coupling of the form $b\|x-y\|^2$ would add diagonal terms and describe a different system.

For two unit pentagons the sharp value simplifies to $L-b$ for all $b\ge0$. At $b=1/10$ it is approximately 1.281966. It reaches zero at $b=L$. A separate theorem gives a sufficient bound for interactions $-2F(x,y)$ with $|F(x,y)|\le b\|x\|\|y\|$.

**Proof.** A sum-of-squares identity on five vertices gives $E_w(x)\ge uL\|x\|^2$. Apply the smaller eigenvalue bound for the comparison matrix with diagonal $uL,vL$ and off-diagonal $-b$ to each coordinate pair, then sum. For equality, take a first pentagon mode $(0,1,t,-t,-1)$ with $t=(\sqrt5-1)/2$. Scale its two copies by the two components of a least eigenvector of the comparison matrix. The construction proves attainment on the specified subspace.

## 2. An exact tolerance for a spectral floor

Let the real symmetric comparison matrix $M$ have diagonal entries $a,c$ and off-diagonal $-b$, with $b\ge0$. Its form is $Q(x,y)=ax^2-2bxy+cy^2$. Vary all three coefficients independently by at most $d\ge0$ in absolute value, retaining symmetry. Given $s<\min(a,c)$, every matrix in that box satisfies $Q'(x,y)\ge s(x^2+y^2)$ for all real $x,y$ exactly when

$$
d(a+c-2s+2b)\le(a-s)(c-s)-b^2.
$$

The least favorable corner has coefficients $(a-d,b+d,c-d)$. Replacing $x,y$ by $|x|,|y|$ bounds all other perturbed forms from below by this corner. The shifted determinant there is affine in $d$ because the quadratic terms cancel. For necessity the vector $(c-s+b,a-s+b)$ tests the limiting direction.

## 3. Five tests for three strict guarantees

Fix force bounds $j,k\ge0$, displacement limits $p,q>0$ and an energy limit $h$. We require every perturbed matrix with coefficients $(A,B,C)$ to satisfy both conditions below.

- Every nonnegative pair $x,y$ satisfying $Ax-By\le j$ and $Cy-Bx\le k$ has $x<p$ and $y<q$.
- For all real $x,y$, the gain $jx+ky-(Ax^2-2Bxy+Cy^2)/2$ is less than $h$.

Put $D=ac-b^2-d(a+c+2b)$. These universal requirements hold **if and only if** the following five inequalities hold.

$$
\begin{aligned}
a-d&>0,\\
D&>0,\\
cj+bk+d(k-j)&<pD,\\
bj+ak+d(j-k)&<qD,\\
cj^2+2bjk+ak^2-d(j-k)^2&<2hD.
\end{aligned}
$$

All five are affine in $d$. At the adverse corner, loss of the first diagonal or determinant permits a displacement violating a strict limit. Otherwise the inverse has nonnegative entries and bounds both displacements. Solving at that corner attains the two component bounds. Completing the square gives the exact maximum gain at the same solution. For other entries, comparison on nonnegative displacements and absolute values in the gain proves sufficiency.

## 4. A check of published comparison data

De Luca, Silverstein and Torroba give the following inputs in [A Frontier de Sitter model in M theory, v1](https://arxiv.org/abs/2612.30255v1), §5.1.2, equation (5.25).

$$
M=\begin{pmatrix}0.979&-0.052\\-0.052&0.315\end{pmatrix},\qquad
(j,k)=(4.10\times10^{-7},2.36\times10^{-5}).
$$

We take these displayed decimals as exact rational comparison inputs. The two displacement limits in (5.27) are $4.44\times10^{-6}$ and $7.57\times10^{-5}$. The gain limit from (5.29) is $8.94\times10^{-10}$.

| Quantity | Checked value |
| --- | --- |
| Determinant | 0.305681 |
| Least eigenvalue | Strictly between 0.310952 and 0.310953 |
| First coordinate of the inverse applied to the force | $27127/6113620000$ |
| Second coordinate | $578143/7642025000$ |
| Maximum quadratic gain | $1092646191/1222724000000000000$ |

We add an independent sensitivity question. Holding the two force bounds fixed, how much **absolute entrywise uncertainty** can these particular claims withstand?

| Required guarantee | Exact condition |
| --- | --- |
| Spectral lower bound of 0.31 | $d\le641/778000\approx0.0008239075$ |
| Both displacement limits and the energy limit together | $d<21841/734928000\approx0.0000297186$ |

The first displacement inequality becomes an equality at the smaller threshold. The remaining limits still have slack there. Consequently the strict guarantee fails at that endpoint. This sensitivity model is an additional mathematical test. It does not assign uncertainties to the authors’ physical parameters.

## 5. Eliminating a constrained block

For finite real coordinate vectors, consider $x^TAx+2z^TBx+z^TPz$ with residual $r=Bx+Pz$. If $P$ is negative semidefinite and $r=0$, this form is at least $x^TAx$, the sign argument behind (5.28). For an approximate solve, if $x^TAx\ge s\|x\|^2$ and $z^TPz\le-m\|z\|^2$ for all inputs with $m>0$, the form is bounded below by

$$
s\|x\|^2-\frac{\|r\|^2}{m}.
$$

This follows by expanding $\|mz+r\|^2\ge0$. The result assumes the stated block bounds. It does not assert that the physical operators satisfy them.

## Scope and reproduction

The Lean project checks the finite comparison arguments, the specified rational data and the pentagon theorems. It does not derive the physical estimates, establish a stationary solution, validate the M-theory assumptions or prove a de Sitter vacuum. The pentagons are a separate mathematical application. No priority or source-author endorsement is claimed.

The standalone revision uses Lean and Mathlib 4.36.0. Challenge contains the target statements with placeholders. Solution contains their proofs. From the standalone root with the pinned toolchain and a supported sandbox, run

~~~sh
lake exe cache get
lake build Challenge Solution
lake comparator --config=coupled-stability.comparator.json
python3 -I check_bounds.py
~~~

The Python calculation uses exact arithmetic and separate test cases. The Lean proofs do not depend on its output.

Christopher Brock directed the research and is responsible for this formalization. OpenAI Codex agents developed the mathematical arguments, Lean proofs, calculations and exposition. The comparison inputs and original physical application are due to G. Bruno De Luca, Eva Silverstein and Gonzalo Torroba. See their [paper](https://arxiv.org/pdf/2612.30255v1) and [supplement](https://github.com/gbdl/ds-frontier). The pentagon calculation builds on [Study 02](https://github.com/primaryhosting/brockian-mathematics/tree/f70e583150bd8460dfe22ab22b26ebaa25a961c4).
