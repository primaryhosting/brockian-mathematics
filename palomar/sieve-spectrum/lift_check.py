"""Check the squarefree lifting statement at the level of individual paths."""
from collections import Counter
from functools import lru_cache
from wheel_check import direct


def radical(n):
    r = 1
    p = 2
    while p*p <= n:
        if n % p == 0:
            r *= p
            while n % p == 0:
                n //= p
        p += 1
    return r * n


@lru_cache(None)
def paths(n):
    return tuple(direct(n))


def check(m):
    r = radical(m)
    d = m // r
    expected = Counter({path: d for path in paths(r)})
    observed = Counter()
    for path in paths(m):
        base = tuple(sorted(x % r for x in path))
        if len(set(base)) != len(path) or base not in expected:
            raise AssertionError((m, path, base))
        for a in path:
            for b in path:
                if ((a-b) % m in (3, m-3)) != ((a-b) % r in (3, r-3)):
                    raise AssertionError((m, path, a, b))
        observed[base] += 1
    if expected != observed:
        raise AssertionError((m, expected, observed))
    return d, len(paths(m))


if __name__ == "__main__":
    cases = [check(m) for m in range(15, 15001, 15)]
    print("Checked", len(cases), "moduli including", sum(d>1 for d,_ in cases), "nontrivial lifts.")
    print("Verified individual component maps for", sum(k for _,k in cases), "paths.")
