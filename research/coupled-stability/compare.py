#!/usr/bin/env python3
"""Exact rational evaluation of Study 06's two uncertainty theorems.

Input coefficients a,b,c mean [[a,-b],[-b,c]]. The radius is an absolute
bound per independent entry. j,k are fixed nonnegative force bounds.
The implementation is separate from the formal proofs.
"""
import argparse
from fractions import Fraction as F
import json


def evaluate(matrix, force, limits, floor, radius):
    a, b, c = map(F, matrix)
    j, k = map(F, force)
    p, q, h = map(F, limits)
    s, d = F(floor), F(radius)
    if min(b, j, k, d) < 0 or min(p, q) <= 0 or s >= min(a, c):
        raise ValueError("Require b,j,k,d >= 0, p,q > 0 and s < min(a,c).")
    # Each strict test has margin m - t*d. There is no division by the
    # determinant and no assumption that the perturbed matrix stays invertible.
    D = a*c-b*b
    T = a+c+2*b
    tests = {
        "first_diagonal": (a, F(1)),
        "determinant": (D, T),
        "first_displacement": (p*D-c*j-b*k, p*T+k-j),
        "second_displacement": (q*D-b*j-a*k, q*T+j-k),
        "gain": (2*h*D-c*j*j-2*b*j*k-a*k*k, 2*h*T-(j-k)**2)
    }
    failed = [name for name, (m, t) in tests.items() if m <= t*d]
    # Larger boxes contain the nominal system, so nominal failure is final.
    if any(m <= 0 for m, _ in tests.values()):
        joint = {"admissible": "empty"}
    else:
        roots = {name: m/t for name, (m, t) in tests.items() if t > 0}
        cutoff = min(roots.values())
        joint = {"admissible": "0 <= d < " + str(cutoff),
                 "limiting_tests": [n for n in roots if roots[n] == cutoff]}
    spec = ((a-s)*(c-s)-b*b)/(T-2*s)
    return {
        "radius": str(d),
        "spectral_floor": {"value": str(s), "passes": d <= spec,
                           "admissible": "0 <= d <= " + str(spec) if spec >= 0 else "empty"},
        "response_and_gain": {**joint, "passes": not failed, "failed_tests": failed}
    }


def number(value):
    try:
        return F(value)
    except (ZeroDivisionError, ValueError) as err:
        raise argparse.ArgumentTypeError("expected a decimal or fraction") from err


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--matrix", nargs=3, type=number, metavar=("A","B","C"),
                    default=[".979",".052",".315"], help="diagonals A,C and off-diagonal -B")
    ap.add_argument("--force", nargs=2, type=number, metavar=("J","K"),
                    default=["4.10e-7","2.36e-5"])
    ap.add_argument("--limits", nargs=3, type=number, metavar=("P","Q","H"),
                    default=["4.44e-6","7.57e-5","8.94e-10"])
    ap.add_argument("--floor", type=number, default="0.31")
    ap.add_argument("--radius", type=number, default="0")
    args = ap.parse_args()
    try:
        result = evaluate(**vars(args))
    except ValueError as err:
        ap.error(str(err))
    print(json.dumps(result, indent=2))
    return 0 if result["spectral_floor"]["passes"] and result["response_and_gain"]["passes"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
