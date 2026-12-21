"""Independent rational enclosures for the weighted pentagon (Python 3.9+).

Scale the weights to integers. Eliminate the last coordinate using sum x = 0.
The 4 by 4 excess form is positive definite exactly below the gap. Test the
leading principal minors by fraction-free elimination. We only divide after
checking positive pivots. No trigonometry, eigenvalue library or Lean code.
"""
from itertools import combinations
from math import isqrt
from fractions import Fraction as Q


def below(weights, numerator, denominator):
    # Compare the gap for integer weights to numerator/denominator.
    z = [[int(i == j) - int(i == 4) for j in range(4)] for i in range(5)]
    d = [[a - b for a, b in zip(z[i], z[(i+1) % 5])] for i in range(5)]
    a = [[denominator * sum(w * row[i] * row[j] for w, row in zip(weights, d))
          - numerator * (1 + int(i == j)) for j in range(4)] for i in range(4)]
    prev = 1
    for k in range(4):
        pivot = a[k][k]
        if pivot <= 0:
            return False
        for i in range(k+1, 4):
            for j in range(k+1, 4):
                a[i][j] = (a[i][j]*pivot - a[i][k]*a[k][j]) // prev
        prev = pivot
    return True


def enclose(w, scale):
    # All samples are nonnegative with trace 10. The interval is in original units.
    lo, hi = 0, 10 << 24
    while hi-lo > 1:
        mid = (hi+lo)//2
        if below(w, scale*mid, 1 << 24):
            lo = mid
        else:
            hi = mid
    return Q(lo, 1 << 24), Q(hi, 1 << 24)


def verify():
    unit = 10**14
    root = isqrt(5*unit**2)
    lmin = Q(5*unit-root-1, 2*unit)
    lmax = Q(5*unit-root, 2*unit)
    assert lmin**2 - 5*lmin + 5 > 0 > lmax**2 - 5*lmax + 5
    # Every weak composition of 10 into five parts, in half-unit increments.
    total = uniform = zeros = 0
    for dividers in combinations(range(14), 4):
        pts = (-1,) + dividers + (14,)
        w = [b-a-1 for a, b in zip(pts, pts[1:])]
        assert sum(w) == 10 and min(w) >= 0
        lo, hi = enclose(w, 2)
        total += 1
        if w.count(0) >= 2:
            assert lo == 0 and not below(w, 0, 1)
            zeros += 1
        if w == [2]*5:
            assert lo < lmin < lmax < hi
            uniform += 1
            continue
        # Enclose both sides conservatively. The right side decreases with g.
        assert hi < lmin
        error = sum(Q(v-2, 2)**2 for v in w)
        assert error + 5*(1-lo/lmax)**2 <= (20-8*hi)*(lmin-hi)
    assert total == 1001 and uniform == 1
    print(f"Half-unit grid: {total} weights, {zeros} disconnected, {uniform} optimum, 0 mismatches")

    # Round phi down, keeping the total weight exact. The error in the gap is
    # bounded by four times the largest edge error via sum (x_i - x_next)^2 <= 4 ||x||^2.
    phi = (unit+root)//2
    u = [2*unit, phi-unit, -phi, -phi, phi-unit]
    for i in range(-50, 51):
        w = [100*unit + i*v for v in u]
        assert min(w) >= 0 and sum(w) == 500*unit
        lo, hi = enclose(w, 100*unit)
        tol = Q(4, unit)
        t = Q(i, 100)
        if i:
            assert t*t/2 <= lmin - hi - tol <= lmax - lo + tol <= 10*t*t
        else:
            assert lo < lmin < lmax < hi
    print("Wave: 101 parameters from -1/2 to 1/2, 0 mismatches")
    assert (20-8*(Q(999,1000)*lmin))*lmax/5000 - Q(1,10**6) < Q(1,400)
    print("At 99.9% of the optimum, the RMS bound is below 5%.")


if __name__ == "__main__":
    verify()
