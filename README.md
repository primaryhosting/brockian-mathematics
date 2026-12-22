# Modular spectral recovery for rooted products with odd prime cycles

Let \(p\) be an odd prime and \(L_p\) the integral Laplacian of the cycle on
\(\mathbb Z/p\mathbb Z\). For a nonempty square integer matrix \(A\) with a
marked coordinate \(r\), form \(A\otimes I+E_{rr}\otimes L_p\). When \(A\)
is an attachment graph Laplacian, this is the Laplacian of the ordinary
rooted product with outer graph \(C_p\).

The main theorem says that congruence of two product characteristic
polynomials modulo \(p^2\) forces congruence modulo \(p\) of the attachment
characteristic polynomials and of the root principal-minor characteristic
polynomials. A root principal minor deletes the marked row and column and
retains every other entry. Attachment sizes can differ. The theorem holds
for integer matrices without symmetry or connectedness assumptions. The
sharpness theorem takes \(p=5\) and compares the middle and endpoint
rootings of a three-vertex path. Their product polynomials agree modulo 5
and differ modulo 25.

## Proof idea

Write \(P\) for the attachment characteristic polynomial and \(Q\) for
the characteristic polynomial of its root principal minor. The forward
rooted-product determinant is \(\det(P I-Q L_p)\), the homogenization
of the cycle characteristic polynomial evaluated at \(P,Q\). Modulo \(p\)
the cycle shift minus the identity is nilpotent, so its Laplacian
characteristic polynomial reduces to \(X^p\). The next coefficient in the
integer cycle polynomial is \(-2p\). Thus the product modulo \(p\) gives
\(P^p\) and determines \(P\bmod p\) by Frobenius injectivity. After
removing that term, the second digit gives a correction whose linear term
in \(Q\) is \(-2P^{p-1}Q\). In the difference for two candidate values of
\(Q\bmod p\), factor out the difference of those values. The linear term
then contributes \(-2P^{p-1}\), of strictly larger degree in \(X\) than
the contributions from higher powers of \(Q\). This uses the degree bound
from deleting one row and column. The coefficient \(-2\) is nonzero at
every odd prime.

The rooted-product construction and forward characteristic polynomial
formulas provide the background. The submission focuses on how much of
the two factor polynomials can be recovered from coefficient data at two
prime-power precisions. Priority for this inverse statement has not been
established. [Godsil–McKay](https://doi.org/10.1017/S0004972700007760) · [Heydari–Taeri](https://doi.org/10.1016/j.laa.2008.05.016) · [Shan–Liu](https://arxiv.org/abs/2412.18759)

Christopher Brock directed the research program and is responsible for the
formalization. Codex agents developed the argument, formalized the proof,
and drafted the accompanying materials. The Lean solution uses mathlib
and the standard Lean axioms listed in `prime-cycle-recovery.comparator.json`. The statement
module uses Mathlib and gives explicit mathematical definitions for the
matrices and coefficient reduction. This project uses the MIT license.

## Reproduce the checks

Use the Lean version pinned in `lean-toolchain`.

```sh
lake exe cache get
lake build
scripts/verify-comparator.sh .
```

The Comparator helper adds the bundled con-ron and NanoDa kernels to a temporary copy of the configuration. It leaves `prime-cycle-recovery.comparator.json` in Palomar's intake format.
