"""Check nine lower bounds for the degree-4999 polynomial and its derivative.

The full prefix is used as a separate audit of the compressed inputs.
The identification with the form and the infinite tail are separate obligations.
"""
from fractions import Fraction as Q
from math import ceil, isqrt

from check_501029_signs import coefficients, require, check_tail

EDGES = [0, 360, 380, 400, 540, 880, 930, 950, 975, 992]
CUTS = [6, 9, 5, 20, 44, 108, 162, 323, 1425]
SIGNS = [1, 1, -1, -1, -1, -1, 1, 1, 1]
SCALE = 10000


def divisor(n):
    return next((p for p in range(2, isqrt(n)+1) if n % p == 0), n)


def compressed(cap):
    """Use no prime count beyond cap. Every nonprime has smaller factors."""
    require(2*cap > max(CUTS), "missing large composite factors")
    a = coefficients(cap)
    for n in range(cap+1, max(CUTS)+1):
        p = divisor(n)
        if p == n:
            a.append(None)
        else:
            a.append(a[p]*a[n//p] - (p*a[n//(p*p)] if n % (p*p) == 0 else 0))
    return a


def bounds(cap, audit):
    a = compressed(cap)
    require(all(c is None or c == audit[n] for n, c in enumerate(a)), "Hecke audit")
    out = []
    for i, (k, sign) in enumerate(zip(CUTS, SIGNS)):
        l, r = EDGES[i:i+2]
        d = int(i in (2, 6))
        m = k+1
        rho = Q(r, 1000)*Q(m+1, m)**(1+d)
        require(rho < 1, "tail ratio")
        z = -ceil(SCALE*m**(1+d)/(1-rho))
        # Independently enclose the entire omitted polynomial with |a_n| <= n.
        exact = Q(0)
        for n in range(len(audit)-1, k, -1):
            exact = abs(audit[n])*(n-1)**d + Q(r, 1000)*exact
        require(z <= -SCALE*exact, "seed underestimates tail")
        for n in range(k, d, -1):
            c = -n if a[n] is None else sign*a[n]
            require(c <= sign*audit[n], "unsafe substitution")
            z = SCALE*c*(n-1)**d + min(l*z, r*z)//1000
        out.append(z)
    return out


def main():
    check_tail()
    audit = coefficients()
    require(all(abs(c) <= n for n, c in enumerate(audit)), "finite linear growth")
    require([p+1-audit[p] for p in (5, 7)] == [9, 13], "reduction counts")
    z = bounds(887, audit)
    require(z == [208, 86, 13849, 68, 402, 400, 20025, 79, 84], "nine windows")
    require(min(z) > 10, "insufficient margin")
    negative = bounds(883, audit)[-1]
    require(negative == -2026 and negative - 10 == -2036, "unexpected control")
    primes = sum(divisor(n) == n for n in range(2, 888))
    updates = sum(CUTS)-2
    print("PASS: scaled bounds", z, "residual margin", Q(min(z)-10, SCALE))
    print("PASS: primes", primes, "steps", updates, "control after tail", negative - 10)


if __name__ == "__main__":
    main()
