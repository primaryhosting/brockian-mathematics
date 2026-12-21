# How close to uniform is a weighted pentagon with nearly optimal spectral gap?

**Riemann Lab · Pentagonal spectral geometry · Study 2**

[Move the edge weights](https://torus.riemannlab.com/share/pentagon-weights.html) · [Study 1, hearing the pentagon](https://torus.riemannlab.com/share/pentagon.html)

Suppose a five-cycle, with average edge weight one, retains at least 99.9% of the uniform spectral gap. How different can its weights be? Their root mean square deviation from one is **less than 5%**. The estimate below also gives a family showing why the square root of the gap deficit is the right order for estimating this deviation.

## Statement

Write φ = (1+√5)/2, λ = 3−φ, and index edges by i in ℤ/5ℤ, from vertex i to i+1. Take real weights w with sum five. Call g admissible if every real vector x of sum zero satisfies

$$
B_g(x,x) = \sum_i w_i(x_i-x_{i+1})^2 - g\sum_i x_i^2 \ge 0.
$$

For nonnegative weights the largest admissible g is the second eigenvalue of the weighted Laplacian, counting multiplicities. It is zero when the positive-weight edges disconnect the graph. The statements use this variational definition directly.

**Stability.** For every admissible g, we have g ≤ λ and

$$
\sum_i (w_i-1)^2 + 5(1-g/\lambda)^2 \le (20-8g)(\lambda-g).
$$

The value λ is admissible exactly for the uniform weights. The estimate also works with signed weights. At g = 0.999λ, dividing the bound on the squared deviations by five and taking a square root gives the opening example.

**Quadratic scale.** Put u = (2, φ−1, −φ, −φ, φ−1). For |t| ≤ 1/2 the weights 1+tu are nonnegative with sum five. Their squared displacement is 10t². If G(t) is the greatest admissible value, then

$$
t^2/2 \le \lambda-G(t) \le 10t^2.
$$

In particular one cannot bound the root mean square deviation by a constant times the gap deficit for all weights close to uniform. These constants need not be optimal.

## Why the inequality holds

1. Pair two independent zero-mean harmonics of the regular pentagon. Their combined weighted energy depends only on the sum of the weights, giving g ≤ λ. For uniform weights and zero-mean x, the sum of the squares of (φ−1)xᵢ−xᵢ₊₁−xᵢ₋₁ equals (2φ−1) times the energy excess at λ. This proves attainability.
2. For each j rotate the vector (a,a−1,2−4a,a−1,a), a=1/λ, to put its first coordinate at j. Call the result xⱼ. Use the centered coordinate vector yⱼ=eⱼ−𝟙/5. The mixed term B_g(xⱼ,yⱼ) is precisely wⱼ−g/λ because the preceding edge has zero drop. Cauchy–Schwarz applies to this positive semidefinite form on the zero-mean subspace even at its degenerate endpoint.
3. Sum the five squared inequalities. The sum of the products B_g(xⱼ,xⱼ)B_g(yⱼ,yⱼ) is (20−8g)(λ−g) minus (φ−3/2) times the uniform energy excess of the vector w−𝟙 at λ. The subtracted term is nonnegative. Expanding the sum of (wⱼ−g/λ)² gives the displayed stability estimate.
4. On the wave family the perturbation of the energy factors through the uniform residual from step 1. The squared norm of its partner vector is at most 13 times the squared norm of x. Completing a square gives the admissible lower bound λ−10t². The stability inequality gives the other side for g ≥ 0. Negative g automatically obey the upper estimate in this parameter range.

## Context and scope

Steinerberger and Thomas study extremal eigenvalues of normalized weighted graphs in [Conformally rigid graphs](https://arxiv.org/abs/2402.11758). Uniform optimality on a cycle already follows from averaging over rotations. This study focuses on a quantitative inverse estimate and an explicit family for the five-cycle. It treats only the lower spectral gap. No claim of priority, optimal constants or human peer review is made.

The proof package uses Lean 4.36.0. Run `lake exe cache get` and `lake build Solution` from the package root. The comparator identifies the selected statements. The separate challenge carries their intentionally unfilled proofs. The Lean inequalities express admissibility directly, without requiring a numerical eigensolver. The rounded numerical illustration and browser plots are separate calculations.

Christopher Brock directs and maintains this project. OpenAI Codex agents developed the argument, implementation and exposition.
