"""Exhaustive binary coordinate restrictions of grouped powers of W'_2.

Run with Python 3.8+ and no dependencies. The search ranges over ordered
nonempty codebooks A,B at n=1,2,3. It does not bound general linear maps.
"""
from itertools import combinations, product
from math import prod


def codebooks(words):
    return [subset for size in range(1, len(words) + 1)
            for subset in combinations(words, size)]


def grouped_matrix(words):
    """Entry at ((a,b),(c,d)) is the product of W'_2 entries over positions."""
    w = ((1, 0, 0, 2),
         (0, 1, 0, 0),
         (0, 0, 1, 0),
         (2, 0, 0, 1))
    pairs = list(product(words, repeat=2))
    rows = [tuple(2*x + y for x, y in zip(a, b)) for a, b in pairs]
    return [[prod(w[i][j] for i, j in zip(row, col)) for col in rows]
            for row in rows]


def identity_on(matrix, indices):
    """Direct principal-submatrix check, independent of the differences."""
    for i in indices:
        row = matrix[i]
        for j in indices:
            if row[j] != (i == j):
                return False
    return True


def display(code):
    return "{" + ", ".join("".join(map(str, word)) for word in code) + "}"


def enumerate_codes(n):
    words = list(product((0, 1), repeat=n))
    codes = codebooks(words)
    matrix = grouped_matrix(words)
    index = {pair: i for i, pair in enumerate(product(words, repeat=2))}
    differences = [tuple(x-y for x, y in zip(a, b)) for a, b in index]
    valid = maximum = maximizers = 0
    witness = None
    for a, b in product(codes, repeat=2):
        selected = [index[pair] for pair in product(a, b)]
        size = len(selected)
        injective = len({differences[i] for i in selected}) == size
        identity = identity_on(matrix, selected)
        if injective != identity:
            raise AssertionError((n, a, b, injective, identity))
        if not injective:
            continue
        valid += 1
        if size > maximum:
            maximum, maximizers, witness = size, 0, (a, b)
        if size == maximum:
            maximizers += 1

    if n == 2:
        # Preserve this specific orientation of the two codebooks.
        witness = (((0, 0), (0, 1), (1, 0)), ((0, 0), (1, 1)))
    a, b = witness
    selected = [index[pair] for pair in product(a, b)]
    if (len(selected) != maximum or not identity_on(matrix, selected)
            or len({differences[i] for i in selected}) != maximum):
        raise AssertionError("invalid maximizing witness")
    print(f"n={n}  tested={len(codes)**2}  valid={valid}  maximum={maximum}"
          f"  maximizers={maximizers}")
    print(f"  A={display(a)}  B={display(b)}  |A|*|B|={len(a)}*{len(b)}={maximum}")


if __name__ == "__main__":
    print("Ordered pairs of nonempty subsets of the binary n-cube")
    print("Valid means that (a,b) -> a-b is injective over the integers.")
    for length in (1, 2, 3):
        enumerate_codes(length)
    print("All pairs checked. Injectivity agreed with an identity submatrix")
    print("of grouped (W'_2)^n on rows and columns A x B in every case.")
    print("These maxima apply only to coordinate restrictions for n=1,2,3.")
    print("They give no upper bound for general linear maps.")
