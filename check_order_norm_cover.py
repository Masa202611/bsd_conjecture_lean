"""Check the norm-Euclidean covering for the cubic field of the 11a1 descent.

All interval endpoints are integers. The coordinate intervals are scaled by
32, so the homogeneous cubic norm is scaled by 32**3.
"""

from fractions import Fraction
from itertools import product


# Each tuple gives the coefficient and the exponents of a, b, and c.
NORM_TERMS = (
    (1, 3, 0, 0), (2, 2, 1, 0), (4, 2, 0, 1), (6, 1, 1, 1),
    (8, 1, 0, 2), (-2, 0, 3, 0), (-4, 0, 2, 1), (4, 0, 0, 3),
)
GRID = 16
SCALE = 2 * GRID


def multiply(left, right):
    products = [x * y for x in left for y in right]
    return min(products), max(products)


def powers(lo, hi):
    square_lo = 0 if lo <= 0 <= hi else min(lo**2, hi**2)
    return (1, 1), (lo, hi), (square_lo, max(lo**2, hi**2)), (lo**3, hi**3)


def norm_bound(a, b, c):
    lo = hi = 0
    for coefficient, i, j, k in NORM_TERMS:
        left, right = multiply(multiply(a[i], b[j]), c[k])
        lo += min(coefficient * left, coefficient * right)
        hi += max(coefficient * left, coefficient * right)
    return max(abs(lo), abs(hi))


def main():
    shifts = sorted(product((-1, 0, 1), repeat=3), key=lambda shift: sum(map(abs, shift)))
    tables = [
        {shift: powers(2 * i - GRID + SCALE * shift, 2 * i - GRID + 2 + SCALE * shift)
         for shift in (-1, 0, 1)}
        for i in range(GRID)
    ]
    largest = shifted_boxes = 0
    for i, j, k in product(range(GRID), repeat=3):
        for sx, sy, sz in shifts:
            bound = norm_bound(tables[i][sx], tables[j][sy], tables[k][sz])
            if bound < SCALE**3:
                largest = max(largest, bound)
                shifted_boxes += (sx, sy, sz) != (0, 0, 0)
                break
        else:
            raise AssertionError(f"Uncovered box {(i, j, k)}")

    print(f"Verified {GRID**3} boxes, with {shifted_boxes} nonzero shifts.")
    print(f"Uniform upper bound for the absolute norm: {Fraction(largest, SCALE**3)}.")


if __name__ == "__main__":
    main()
