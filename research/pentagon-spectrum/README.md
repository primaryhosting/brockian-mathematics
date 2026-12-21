# When the pentagon eigenvalue occurs in graphs of paired units

**Riemann Lab · Pentagonal spectral geometry · Study 1**

[Listen to the two graphs](https://torus.riemannlab.com/share/pentagon.html) · [Nine target statements](Challenge.lean) · [Lean proofs](Solution.lean) · [Authorship and methods](formalization.yaml)

A pentagon and a pair of paths can share an exact eigenvalue. Which primes make this happen? The answer is a test on the last residue modulo fifteen. This is a finite graph result. No statement about infinitely many prime pairs or zeta zeros is implied.

## The result

Let p be a prime greater than 5. Set M = 3p. Retain a in ℤ/Mℤ if both a and a+2 are coprime to M. Join residues differing by 3 in either direction. Let A be the adjacency matrix of the induced graph, H = 2I − A, and φ = (1+√5)/2. The diagonal is two even at the ends of a path.

**Claim.** The pentagon’s first positive Laplacian eigenvalue, 3 − φ, occurs for H exactly when p modulo 15 is 1, 2, 13 or 14. Whenever it occurs, every eigenfunction for this value is a scalar multiple of any nonzero one. The value 2 − φ has the same occurrence criterion.

### 1. Cut a cycle at two forbidden points

Coprimality at 3 leaves just a ≡ 2 (mod 3). Addition by 3 traverses these p residues in one cycle and steps by 3 modulo p. Two points are excluded modulo p, namely 0 and −2. If j is the representative strictly between 0 and p satisfying 3j ≡ −2 (mod p), the two resulting paths have j−1 and p−j−1 vertices. Neither is empty since p>5. The later case M=195 is a separate example outside M=3p with p prime.

### 2. A five-step recurrence on each path

For the k-vertex path, expand the tridiagonal determinant Pₖ(x)=det(xI−H) along its last row. Then P₀=1, P₁=x−2 and Pₖ₊₂=(x−2)Pₖ₊₁−Pₖ. At x=3−φ, put y=x−2. Since y²=y+1, the first seven values are

    P₀=1,  P₁=y,  P₂=y,  P₃=1,  P₄=0,  P₅=−1,  P₆=−y.

The recurrence now yields Pₖ₊₅=−Pₖ by induction. Hence the determinant vanishes precisely for k ≡ 4 (mod 5). For x=2−φ the first seven values are 1, −φ, φ, −1, 0, 1, −φ. The recurrence repeats every five indices. The same test follows. Every path has simple spectrum because an eigenvector is determined by its first component via the tridiagonal recurrence and the real symmetric operator is diagonalizable.

### 3. A congruence classification

The path test says 5 divides j or p−j. Both cannot hold since p>5 is prime.

| p mod 3 | j | p−j | Allowed p mod 5 | Allowed p mod 15 |
| --- | --- | --- | --- | --- |
| 1 | (2p−2)/3 | (p+2)/3 | 1 or 3 | 1 or 13 |
| 2 | (p−2)/3 | (2p+2)/3 | 2 or 4 | 2 or 14 |

At M=39, the component sizes are 4 and 7. At M=195, reduction modulo 5 forces every surviving run to have at most three vertices, so both special values disappear. We prove the exclusion directly whenever M > 6 is divisible by five. For multiples of 15, compare the existing [multiplicity project](https://github.com/primaryhosting/brockian-mathematics/tree/c296fd1975b1c9630d928a597b0822e6839d04ca). The [pentagon calculation](https://github.com/primaryhosting/brockian-mathematics/blob/23235b25ca821cad3cb52fc9942ba945e3e453b5/Brockian/ConnectivityGoldenBridge.lean) and [four-vertex example](https://github.com/primaryhosting/brockian-mathematics/blob/23235b25ca821cad3cb52fc9942ba945e3e453b5/aristotle/pr_ready/BrockianFrontier_PathSpectrum_H4_eigenvalue_golden.lean) are existing points of reference.

## Reproduce the checks

Use Python 3.9 or newer. The script uses only the standard library.

```sh
python3 check_golden_paths.py 10000
```

The script enumerates the graphs, counts maximal paths, and tests characteristic polynomials by exact integer remainders, independently of the audio mapping. Output appears in [experiments.txt](experiments.txt). For the browser demo we also compared all seven presets with direct numerical matrix diagonalization. The sound uses an arbitrary pitch scale. No claim is made that 440 Hz is intrinsic to a pentagon.


## Verification scope

Use Lean 4.36.0 and the dependencies pinned here. Run `lake exe cache get` followed by `lake build Solution`. The declarations at the end of the solution print the axioms used. The separate challenge contains nine intentional proof holes. The comparator specifies those nine targets and permits only the three standard Lean axioms listed there.

The determinant argument illustrates the criterion. The formal proof uses the equivalent eigenfunction recurrence with two boundary cuts and proves equivalence to the matrix statement. The proportionality theorem concerns the pentagon value at 3p. This package makes no priority claim.

Christopher Brock directs and maintains this work. OpenAI Codex developed the arguments and proofs with AI assistance. See the metadata for details.
