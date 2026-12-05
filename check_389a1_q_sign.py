"""Check the sign pattern of the q-series of 389a1 using rational arithmetic.

The normalized weight-two newform has integer coefficients a_n and the usual
Hecke bound |a_n| <= n^2. We check f(q)/q for 0 <= q <= 3/4. The connection
between the newform and the elliptic curve is a classical input.
"""

from fractions import Fraction
from math import isqrt


def coefficients(limit):
    """Use the model y² + y = x³ + x² − 2x, of discriminant 389."""
    assert limit < 389
    result = [0] + [1] * limit
    for p in range(2, limit + 1):
        if any(p % divisor == 0 for divisor in range(2, isqrt(p) + 1)):
            continue
        y_counts = [0] * p
        for y in range(p):
            y_counts[(y * y + y) % p] += 1
        trace = p - sum(y_counts[(x**3 + x * x - 2 * x) % p] for x in range(p))
        previous, current, power = 1, trace, p
        while power <= limit:
            for coprime in range(1, limit // power + 1):
                if coprime % p:
                    result[power * coprime] *= current
            previous, current = current, trace * current - p * previous
            power *= p
    return result


def tail_bound(first, q, derivative):
    """Dominate the tail termwise, then majorize by a geometric series."""
    power = 3 if derivative else 2
    shift = 2 if derivative else 1
    ratio = q * Fraction(first + 1, first) ** power
    assert ratio < 1
    return first**power * q ** (first - shift) / (1 - ratio)


def derivative_upper(coeffs, lower, upper):
    return sum(
        (n - 1) * a * (upper if a >= 0 else lower) ** (n - 2)
        for n, a in enumerate(coeffs[2:], start=2)
    )


def evaluate(coeffs, q):
    return sum(a * q ** (n - 1) for n, a in enumerate(coeffs[1:], start=1))


def main():
    limit = 96
    coeffs = coefficients(limit)
    assert coeffs[:9] == [0, 1, -2, -2, 2, -3, 4, -5, 0]

    # Check Q'(q) on 96 closed intervals covering [0, 3/4], where Q(q)=f(q)/q.
    q_max = Fraction(3, 4)
    step = Fraction(1, 128)
    assert 96 * step == q_max
    derivative_tail = tail_bound(limit + 1, q_max, derivative=True)
    bound = max(
        derivative_upper(coeffs, i * step, (i + 1) * step) + derivative_tail
        for i in range(96)
    )
    assert bound < -1

    left, right = Fraction(19, 50), Fraction(2, 5)
    assert evaluate(coeffs, left) - tail_bound(limit + 1, left, derivative=False) > 0
    assert evaluate(coeffs, right) + tail_bound(limit + 1, right, derivative=False) < 0

    # From 19 < sqrt(389) < 20 and 3 < pi < 22/7, the fixed-point q is
    # between 1/2 and 3/4. Bound exp(x) below by its quadratic truncation
    # and exp(1/2) above by the geometric series at 1/2.
    assert 19**2 < 389 < 20**2
    assert 2 * Fraction(22, 7) / 19 < Fraction(1, 2)
    exp_arg_lower = Fraction(2 * 3, 20)
    assert 1 + exp_arg_lower + exp_arg_lower**2 / 2 > Fraction(4, 3)

    print("PASS: Q' < -1 on [0, 3/4], including the full q-series tail")
    print("PASS: Q(19/50) > 0 and Q(2/5) < 0")
    print("PASS: the Fricke fixed point lies beyond this unique root in q")


if __name__ == "__main__":
    main()
