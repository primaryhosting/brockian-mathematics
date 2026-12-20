# Complete search under a common-denominator bound

Set N = D = 1,000,000. For each squarefree area s between 1 and N, ask whether a rational right triangle of that area has a positive common denominator d at most D. Here d must clear **all three** side lengths. The file `height.csv` gives one triangle at the least such denominator for each represented s. The row s,a,b,c,d specifies sides a/d, b/d and c/d.

## Reproduction

Run in this directory with a C++17 compiler and Python 3.9 or later.

```sh
c++ -std=c++17 -O3 height.cpp -o height
./height > height.csv
python3 audit_height.py
```

Use `python3 audit_height.py ../counts.csv` to cross-check the matching Tunnell counts after generating the full benchmark. Use `./height 1000000 1000000 --all > all.csv` for every distinct reduced triangle, with each pair of legs in increasing order. The first argument sets N, the second D. Both must be positive integers at most one million.

## Why the finite search suffices

Write a candidate triangle as (a,b,c)/d. Divide its integer numerators by their common factor g to obtain a primitive integer right triangle. Euclid’s classification gives coprime parameters u > v > 0 of opposite parity. Its legs are u²−v² and 2uv. Its area A satisfies

    A = uv(u−v)(u+v),      g² A = s d².

Because s is squarefree, g divides d. Indeed for each prime, twice its exponent in g is at most one plus twice its exponent in d. Thus A = s r² with r = d/g ≤ d. Conversely any such parameters give a triangle of area s upon dividing the sides by r. Finding the least r among the primitive triples therefore finds the least possible common denominator.

Put M = N D². Every qualifying pair has A ≤ M. First,

    A − (u³−u) = u(v−1)(u²−v²−v−1) ≥ 0.

Consequently u³−u ≤ M. Second, if 2v ≤ u, then (u−v)(u+v) ≥ 3u²/4. If 2v ≥ u, then v(u+v) ≥ 3u²/4. Combining these estimates gives

    min(v, u−v) ≤ floor(4M / (3u³)).

The search visits just the two endpoint intervals at every u, avoiding double-counting their intersection. The four factors u, v, u−v and u+v are pairwise coprime for an admissible pair. In particular a common divisor of the last two must divide 2 and both factors are odd. The program therefore extracts the squarefree part and the square root of the square part of each factor separately and multiplies the four results. It accepts a row only after checking the coprimality requirement.

## Formal scope and numerical checks

`RiemannLab.Height.window_iff` in `../Euclid.lean` proves the equivalence between a bounded certificate and the existence of admissible parameters in these two intervals for every squarefree s ≤ N and every D. It uses Mathlib’s Pythagorean triple classification and the lemmas in `../HeightBounds.lean`. The C++ implementation and its complete output are computational evidence. The Lean theorem verifies the mathematical search region. It does not audit the compiled binary or certify that a run visited every candidate.

For the accepted input range, M ≤ 10¹⁸ and u ≤ 10⁶. For every visited pair, A ≤ 2u³ min(v,u−v) ≤ 8M/3, even if the pair ultimately fails. The products of the squarefree parts and roots are each at most A. All C++ products fit in unsigned 64-bit integers. The independent Python audit uses arbitrary-precision arithmetic for the larger squared side lengths.

At N = D = 1,000,000 the program visited 815,588,851 opposite-parity candidates, found 20,428 distinct reduced triangles and retained 17,187 distinct squarefree areas. An independent divisor search reproduced the entire reduced-triangle sets at (N,D) = (500,30), (100,100) and (1,1). Python checked the exact triangle identities, the minima within the generated set, and agreement with the area counts. The finite bound does not exclude a triangle with larger denominator.

| Common denominator at most | Distinct squarefree areas ≤ 1,000,000 |
| ---: | ---: |
| 1 | 132 |
| 10 | 1,318 |
| 100 | 3,725 |
| 1,000 | 6,887 |
| 10,000 | 10,284 |
| 100,000 | 13,856 |
| 1,000,000 | 17,187 |
