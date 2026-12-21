#!/usr/bin/env python3
"""Independent finite cross-check of CycleStudy, CycleWave and CycleOrder. Python 3.9+, NumPy.

Construct weighted Laplacians and diagonalize them on the zero-mean subspace.
For signed edges a negative eigenvalue may lie below the constant mode, so
taking the second sorted eigenvalue of the full matrix would be incorrect.
These tests provide numerical examples, not a substitute for the Lean proofs.
"""

from math import sqrt

import numpy as np


def check(n, location, good):
    mask = np.asarray(good)
    if not np.all(mask):
        failed = np.flatnonzero(~mask)
        raise AssertionError(f"n={n}, {location}, failing indices {failed[:8]}")


def projected_edges(n):
    # Row i of D takes x_i - x_(i+1), including the wrap-around edge.
    eye = np.eye(n)
    D = eye - np.roll(eye, 1, axis=1)
    Q = np.linalg.qr(np.ones((n, 1)), mode="complete")[0][:, 1:]
    return D, Q, D @ Q


def test(n):
    # Roundoff budget scales with dimension for dot products and symmetric
    # eigensolves. The factor 256 allows for composing the two, trigonometric
    # evaluations and rearrangement of the inequalities. This is a numerical
    # guard, not a certified error bound. We report the largest allowance.
    tol = 256 * n * np.finfo(np.float64).eps

    def le(name, left, right):
        scale = np.maximum(1.0, np.maximum(np.abs(left), np.abs(right)))
        check(n, name, left <= right + tol * scale)

    def equal(name, left, right):
        le(name, left, right)
        le(name, right, left)

    theta = 2 * np.pi / n
    x = np.cos(theta * np.arange(n))
    y = np.sin(theta * np.arange(n))
    c = np.cos(theta)
    lam = 2 - 2*c
    one = np.ones(n)
    eye = np.eye(n)
    D, Q, F = projected_edges(n)
    equal("orthonormal basis", Q.T @ Q, np.eye(n-1))
    equal("constant removed", Q.T @ one, 0.0)
    if n >= 4:
        # Minimum energy on the complement of the first three modes.
        H = np.linalg.qr(np.column_stack([one, x, y]), mode="complete")[0][:, 3:]
        K = D @ H
        le("separation", 2*lam, np.linalg.eigvalsh(K.T @ K)[0])

    # Nonzero amplitudes at 0.01 spacing, rotated by zero, one or two edges.
    # Reported counts include rotations, even when two spectra coincide.
    def family(harmonic, limit):
        a = np.arange(1, limit+1, dtype=float)/100
        a = np.concatenate((-a[::-1], a))
        d = np.cos(harmonic * theta * np.arange(n))
        w = np.vstack([one + a[:, None]*np.roll(d, k) for k in range(3)])
        return w, np.tile(a, 3)

    linear, t2 = family(2, 100)
    wave, t1 = family(1, 25 if n >= 4 else 0)
    # Include a disconnected graph and both mildly and strongly signed edges.
    # The last row has one negative weight with a positive restricted gap.
    q = -1/(2*(n-1))
    extra = np.vstack([
        one,
        n*eye[0],
        n*(eye[0] + eye[-1])/2,
        one + 0.8*(eye[0]-eye[1]),
        one + 1.5*(eye[0]-eye[1]),
        one + 2*(eye[1]-eye[-1]),
        one + 0.35*x + 0.5*np.sin(2*theta*np.arange(n)),
        one + 0.15*y - 0.4*np.cos(2*theta*np.arange(n)),
        np.concatenate(([q], np.full(n-1, (n-q)/(n-1)))),
    ])
    w = np.vstack([extra, linear, wave])
    equal("sum", w.sum(axis=1), float(n))
    # Project first, then diagonalize Fᵀ diag(w) F for every row.
    eig = np.linalg.eigvalsh(F.T @ (w[:, :, None] * F))
    g = eig[:, 0]
    equal("uniform", g[0], lam)
    le("gap_le", g, lam)
    S = ((w-1)**2).sum(axis=1)
    U = w @ np.cos(2*theta*np.arange(n))
    V = w @ np.sin(2*theta*np.arange(n))
    A = U**2 + V**2
    check(n, "rigid", (np.abs(g-lam) <= tol) == (S <= tol))
    check(n, "signed examples", (g.min() < -tol) and (g[len(extra)-1] > tol))

    # Test both the extremal Rayleigh bound and a smaller admissible bound.
    for h in (g, g-lam):
        loss = lam-h
        le("second_harmonic", lam**2*A, (n*loss)**2)
        le("fourier_stability", (1+c)*(lam**2*S+n*loss**2)+2*c**2*lam*A,
           n*loss*(2*n-(n-1)*h))
        if n == 5:
            equal("pentagon_value", lam, (5-sqrt(5))/2)
            correction = (4*lam-5)/5
            check(n, "pentagon_correction_pos", correction > tol)
            le("pentagon_sharpened", S + 5*(1-h/lam)**2 + correction*A, (20-8*h)*loss)

    # Bounded and capfree require a nonnegative admissible bound.
    valid = g >= -tol
    h = np.clip(g[valid], 0, lam)
    W = w[valid].max(axis=1)
    le("bounded", lam*S[valid], 2*W*n*(lam-h))
    eps = 1-h/lam
    rms = np.sqrt(S[valid]/n)
    le("capfree", rms, eps*sqrt(n-1)+np.sqrt((n-1)*eps**2+2*eps))
    if n == 5:
        near = rms[eps <= 0.001]
        check(n, "pentagon_rms", (len(near) > 1) and np.all(near < 0.047-tol))
        check(n, "pentagon_rms endpoint", 0.002+sqrt(0.002004) < 0.047-tol)

    i = len(extra)
    j = i + len(t2)
    le("linear weights", 0.0, linear)
    le("linear_family lower", (1-np.abs(t2))*lam, g[i:j])
    le("linear_family upper", g[i:j], (1-np.abs(t2)/2)*lam)
    if n >= 4:
        le("wave_data lower", 0.75, wave)
        le("wave_data upper", wave, 1.25)
        equal("wave_data variance", S[j:], n*t1**2/2)
        le("wave_quadratic lower", (1-4*t1**2)*lam, g[j:])
        le("wave_quadratic upper", g[j:], (1-t1**2/5)*lam)
    if n == 5:
        print(f"Pentagon uniform gap {lam:.10f}")
        for label, pos in [("first", j+25), ("second", i+100)]:
            print(f"t = 0.01, {label} harmonic: gap {g[pos]:.10f}, "
                  f"relative loss {100*(1-g[pos]/lam):.7f}%, RMS deviation {100*sqrt(S[pos]/n):.7f}%")
        print(f"Loss ratio (second / first) {(lam-g[i+100])/(lam-g[j+25]):.3f}")
    return np.array([len(w), len(t2), len(t1), (w.min(axis=1) < -tol).sum(),
                     valid.sum(), (g < -tol).sum()])


def order_test(n):
    # These are additional paired tests. Every reordered weight is copied
    # from the original array, so the two sorted multisets must match exactly.
    i = np.arange(n)
    sigma = (2*i) % n
    check(n, "doubling is a permutation", np.array_equal(np.sort(sigma), i))
    theta = 2*np.pi/n
    lam = 2-2*np.cos(theta)
    _, _, F = projected_edges(n)
    tol = 256 * n * np.finfo(np.float64).eps
    amplitudes = (0.001, 0.01, 0.05, 0.125, 0.25)
    for t in amplitudes:
        w = 1+t*np.cos(theta*i)
        reordered = w[sigma]
        check(n, "weight multiset", np.array_equal(np.sort(w), np.sort(reordered)))
        check(n, "positive weights", np.min(w) > tol)
        check(n, "normalization", abs(w.mean()-1) <= tol)
        check(n, "amplitude", np.abs(w-1) <= t+tol)
        check(n, "second wave", np.abs(reordered-(1+t*np.cos(2*theta*i))) <= tol)
        g1, g2 = (np.linalg.eigvalsh((F.T*v) @ F)[0] for v in (w, reordered))
        d1, d2 = lam-g1, lam-g2
        check(n, "positive gaps and losses", min(g1, g2, d1, d2) > tol)
        # No division by the small loss when testing the stated inequalities.
        check(n, "loss ratio lower", d1 <= 8*t*d2+tol)
        check(n, "loss ratio upper", t*d2 <= 5*d1+tol)
        if n == 5 and t == 0.001:
            check(n, "pentagon_125", 125*d1 <= d2+tol)
            print(f"Pentagon t = 0.001, original: gap {g1:.12f}, loss {d1:.12f}")
            print(f"Pentagon t = 0.001, reordered: gap {g2:.12f}, loss {d2:.12f}")
            print(f"Loss ratio (reordered / original) {d2/d1:.3f}, guaranteed minimum 125")
    return len(amplitudes)


if __name__ == "__main__":
    totals = sum(test(n) for n in range(3, 33))
    print(f"n = 3 through 32, {totals[0]} weight vectors including rotations")
    print(f"Second-harmonic cases {totals[1]}, first-harmonic cases {totals[2]}, "
          f"signed cases {totals[3]}")
    print(f"Nonnegative restricted gaps {totals[4]}, negative restricted gaps {totals[5]}")
    pairs = sum(order_test(n) for n in range(5, 32, 2))
    print(f"Additional reordering tests: {pairs} pairs, odd n = 5 through 31, five amplitudes")
    print(f"Maximum scaled tolerance {256*32*np.finfo(np.float64).eps:.3g}")
    print("All finite checks passed.")
