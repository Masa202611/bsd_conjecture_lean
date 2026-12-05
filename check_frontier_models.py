"""Exact small models of two information losses relevant to a BSD argument."""

from fractions import Fraction
from math import factorial, isqrt


def hermite_next(coefficients):
    """Ascending coefficients of H_{n+1} = x H_n - H_n'."""
    result = [0] + coefficients
    for degree, coefficient in enumerate(coefficients[1:], 1):
        result[degree - 1] -= degree * coefficient
    return result


def check_moments(max_order=32):
    gaussian = [1, 0] + [0] * (2 * max_order - 1)
    for degree in range(2, len(gaussian)):
        gaussian[degree] = (degree - 1) * gaussian[degree - 2]

    coefficients = [1]
    for order in range(max_order + 1):
        moments = [
            sum(value * gaussian[degree + power] for degree, value in enumerate(coefficients))
            for power in range(order + 1)
        ]
        assert moments == [0] * order + [factorial(order)], (order, moments)
        coefficients = hermite_next(coefficients)
    print(f"PASS: Gaussian-derivative moments checked exactly through order {max_order}")


def check_integral_precision():
    # Multiplication by these integers agrees modulo p**precision. The cokernels
    # have different orders, even though both maps have rational rank one.
    for p in (2, 3, 5, 7):
        for precision in range(1, 17):
            modulus = p**precision
            assert modulus % modulus == (p * modulus) % modulus
            assert p * modulus != modulus
    print("PASS: equal observations at fixed prime-power precision can hide distinct indices")


def check_389a1_inputs():
    # y^2 + y = x^3 + x^2 - 2x. Its nonidentity 2-torsion has y = -1/2.
    a, b, c, d = 4, 4, -8, 1
    for denominator in (1, 2, 4):
        for numerator in (-1, 1):
            x = Fraction(numerator, denominator)
            assert ((a * x + b) * x + c) * x + d != 0
    discriminant = b*b*c*c - 4*a*c**3 - 4*b**3*d - 27*a*a*d*d + 18*a*b*c*d
    assert discriminant == 16 * 389 and isqrt(discriminant)**2 != discriminant
    print("PASS: the 389a1 two-division cubic is irreducible with nonsquare discriminant")

    # An irreducible Frobenius polynomial at a good prime l != p shows that
    # the two-dimensional mod-p Galois representation is irreducible.
    witnesses = []
    for p in (5, 7, 11):
        for ell in (2, 3, 5, 7, 11, 13):
            if ell == p:
                continue
            point_count = 1 + sum(
                (y*y + y - x**3 - x*x + 2*x) % ell == 0
                for x in range(ell)
                for y in range(ell)
            )
            trace = ell + 1 - point_count
            if all((t*t - trace*t + ell) % p != 0 for t in range(p)):
                witnesses.append((p, ell, trace))
                break
    assert len(witnesses) == 3
    print("PASS: 389a1 mod-p irreducibility witnesses (p, Frobenius prime, trace):", witnesses)


def reduction_kernel(ell, p):
    """Return the kernel on the span of (0,0),(1,0) modulo p."""
    # Use Y = y + 1/2, so Y^2 = x^3 + x^2 - 2x + 1/4.
    half = pow(2, -1, ell)
    square_roots = [[] for _ in range(ell)]
    for y in range(ell):
        square_roots[y*y % ell].append(y)
    points = [None] + [
        (x, y)
        for x in range(ell)
        for y in square_roots[(x**3 + x*x - 2*x + half*half) % ell]
    ]

    def add(first, second):
        if first is None:
            return second
        if second is None:
            return first
        x1, y1 = first
        x2, y2 = second
        if x1 == x2:
            if (y1 + y2) % ell == 0:
                return None
            slope = (3*x1*x1 + 2*x1 - 2) * pow(2*y1 % ell, -1, ell) % ell
        else:
            slope = (y2 - y1) * pow((x2 - x1) % ell, -1, ell) % ell
        x3 = (slope*slope - 1 - x1 - x2) % ell
        return x3, (slope*(x1 - x3) - y1) % ell

    def mul(n, point):
        result = None
        for _ in range(n):
            result = add(result, point)
        return result

    multiples = {mul(p, point) for point in points}
    assert len(points) == p * len(multiples), (ell, len(points), len(multiples))
    return {
        (u, v)
        for u in range(p)
        for v in range(p)
        if add(mul(u, (0, half)), mul(v, (1, half))) in multiples
    }


def check_389a1_local_detectors():
    # The vectors are coordinates in the ordered generators P1=(0,0), P2=(1,0).
    expected = {
        19: (1, 4), 149: (1, 1), 239: (1, 4), 349: (1, 2),
        359: (1, 1), 569: (1, 4), 769: (1, 0),
    }
    # The field of discriminant -11 satisfies the ordinary splitting conditions.
    assert pow(-11, (389 - 1)//2, 389) == pow(-11, (5 - 1)//2, 5) == 1
    for ell, (u, v) in expected.items():
        assert pow(-11, (ell - 1)//2, ell) == ell - 1
        assert (ell + 1) % 5 == 0
        assert reduction_kernel(ell, 5) == {(s*u % 5, s*v % 5) for s in range(5)}, ell

    # Stein's reductions for the c=149 and c=349 classes are nonzero. The
    # determinants below check distinct lines, not the existence of the classes.
    a, b = expected[149], expected[349]
    assert (a[0]*b[1] - a[1]*b[0]) % 5 == 1
    detection_line = expected[19]
    visible = [ell for ell, line in expected.items() if line != detection_line]
    assert visible == [149, 349, 359, 769]
    print("PASS: seven 389a1 reduction kernels mod 5 reproduced, with visible lines at", visible)

    # Monroe's independent example over Q(sqrt(-67)) at p=3.
    expected3 = {5: (0, 1), 41: (1, 1), 53: (1, 1), 233: (1, 2)}
    for ell, (u, v) in expected3.items():
        assert reduction_kernel(ell, 3) == {(s*u % 3, s*v % 3) for s in range(3)}, ell
    print("PASS: four 389a1 reduction kernels for the mod-3 example reproduced")


if __name__ == "__main__":
    check_moments()
    check_integral_precision()
    check_389a1_inputs()
    check_389a1_local_detectors()
