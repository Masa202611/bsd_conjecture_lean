"""Conditional interval certificate for the 501029.a1 normalized q-series.

Run with Python 3.10+ and no dependencies. No floating-point computation
enters the certificate. The first 5000 coefficients use the model
y^2 + y = x^3 + x^2 - 72x + 210 and the good-prime Hecke recurrence.
The theorem for an actual form requires this identification and the
bound |a_n| <= n^2 on all later coefficients.
"""

from fractions import Fraction


N = 501029
M = 5000
GRID = 10**9
SCALE = 10**12
ERROR = SCALE // 1000
RIGHT = 992 * GRID // 1000


def require(test, message):
    if not test:
        raise ValueError(message)


def coefficients(limit=M):
    # Check the discriminant before using good reduction for every p <= limit.
    b2, b4, b6, b8 = 4, -144, 841, 841 - 72**2
    delta = -b2**2*b8 - 8*b4**3 - 27*b6**2 + 9*b2*b4*b6
    require(delta == N and limit < N, "wrong model or cutoff")
    spf = [0] * (limit + 1)
    a = [0, 1]
    for n in range(2, limit + 1):
        if not spf[n]:
            require(N % n != 0, "bad prime in prefix")
            for i in range(n, limit + 1, n):
                if not spf[i]:
                    spf[i] = n
            counts = [0] * n
            for y in range(n):
                counts[(y*y + y) % n] += 1
            a.append(n - sum(counts[(x**3 + x*x - 72*x + 210) % n] for x in range(n)))
        else:
            p = spf[n]
            a.append(a[p]*a[n//p] - (p*a[n//(p*p)] if n % (p*p) == 0 else 0))
    require(a[1:14] == [1, -2, -2, 2, -3, 4, -5, 0, 1, 6, -4, -4, -5], "prefix")
    return a


def check_tail():
    # For 0 <= q <= b, n^3 b^(n-2) bounds both the omitted value
    # and the absolute slope of the n-th term. Ratios decrease with n.
    b = Fraction(RIGHT, GRID)
    n = M + 1
    ratio = b * Fraction(n + 1, n)**3
    require(ratio < 1, "geometric ratio")
    require(n**3 * b**(n-2) / (1-ratio) < Fraction(ERROR, SCALE), "tail too large")
    # 707 < sqrt(N) < 708 and 3 < pi < 4. For x = 2 pi / sqrt(N),
    # 1-x <= exp(-x) <= 1/(1+x). These checks use only those coarse bounds.
    require(707**2 < N < 708**2, "square root bracket")
    require(Fraction(95, 100) < 1-Fraction(8, 707), "fixed point too low")
    require(1/(1+Fraction(6, 708)) < b, "fixed point too high")


def enclosure(coeffs, left, right):
    # Interval Horner with directed rounding. Endpoints are in GRID units,
    # polynomial bounds in SCALE units. Multipliers are nonnegative.
    require(0 <= left <= right <= RIGHT, "outside covered interval")
    lo = hi = 0
    for a in reversed(coeffs):
        lo = a*SCALE + (lo * (left if lo >= 0 else right)) // GRID
        hi = a*SCALE - ((-hi) * (right if hi >= 0 else left)) // GRID
    return lo - ERROR, hi + ERROR


def certify(coeffs, left, right, sign):
    pending = [(left, right)]
    leaves = 0
    margin = None
    while pending:
        l, r = pending.pop()
        lo, hi = enclosure(coeffs, l, r)
        lower = lo if sign == 1 else -hi
        if lower > 0:
            leaves += 1
            margin = lower if margin is None else min(margin, lower)
        else:
            mid = (l+r)//2
            require(l < mid < r, f"unresolved interval {l}/{GRID} to {r}/{GRID}")
            pending.extend([(l, mid), (mid, r)])
    return leaves, Fraction(margin, SCALE)


def main():
    check_tail()
    a = coefficients()
    p = a[1:]
    dp = [i*p[i] for i in range(1, len(p))]
    for low, high, coeffs, sign in [
        (0, 380, p, 1), (380, 400, dp, -1), (400, 930, p, -1),
        (930, 950, dp, 1), (950, 992, p, 1),
    ]:
        leaves, margin = certify(coeffs, low*GRID//1000, high*GRID//1000, sign)
        label = "value" if coeffs is p else "slope"
        print(f"[{low}/1000,{high}/1000] {label} sign {sign:+d}, "
              f"{leaves} intervals, margin >= {margin}")
    print("PASS: two crossings on the upper half-axis under the stated series assumptions.")


if __name__ == "__main__":
    main()
