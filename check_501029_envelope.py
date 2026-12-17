"""Two-sided coefficient bounds for a single 5000-term polynomial.

Only the separate reference audit counts points at primes above the cap.
No assumption |a_n| <= n is needed for composite indices.
"""
from math import isqrt

from check_501029_fused import EDGES, SIGNS, SCALE, divisor
from check_501029_signs import M, check_tail, coefficients, require


def packed_count(p, bits=20, constant=210):
    # Only the central digit collects pairs with identical residues.
    lhs = sum(1 << (bits*((x**3+x*x-72*x+constant) % p)) for x in range(p))
    rhs = sum(1 << (bits*(p-1-(y*y+y) % p)) for y in range(p))
    return (lhs*rhs >> (bits*(p-1))) % (1 << bits)


def envelope(cap):
    require(isqrt(M) <= cap < M, "a missing prime might repeat")
    exact = coefficients(cap)
    low = exact.copy()
    high = exact.copy()
    for n in range(cap + 1, M + 1):
        k, p = 1, n
        while divisor(p) <= cap:
            q = divisor(p)
            k *= q
            p //= q
            if p == 1:
                break
        if p > 1:
            require(p == divisor(p) and k < p and k <= cap, "factor split")
            radius = p * abs(exact[k])
            exact.append(None)
            low.append(-radius)
            high.append(radius)
        else:
            q = divisor(n)
            c = exact[q]*exact[n//q]
            if n % (q*q) == 0:
                c -= q*exact[n//(q*q)]
            exact.append(c)
            low.append(c)
            high.append(c)
    return low[1:], [-x for x in high[1:]]


def scores(lo, neg):
    result = []
    for i, sign in enumerate(SIGNS):
        z = 0
        left, right = EDGES[i:i+2]
        a = lo if sign > 0 else neg
        slope = i in (2, 6)
        for j in range(len(a)-1, int(slope)-1, -1):
            z = SCALE*a[j]*(j if slope else 1) + min(left*z, right*z)//1000
        result.append(z)
    return result


def main():
    check_tail()
    lo, neg = envelope(881)
    z = scores(lo, neg)
    print("152 primes, nine scores", z)
    require(min(z) > 10, "inconclusive")
    # If the previous prime cap is used, certification fails in window 9.
    control = scores(*envelope(877))
    require(control[-1] == -1235 and z[-1] == 926, "boundary regression")
    a = coefficients()[1:]
    primes = [p for p in range(2, 882) if divisor(p) == p]
    require(len(primes) == 152 and all(p*p < 2**20 for p in primes), "digit size")
    require(all(p-packed_count(p) == a[p-1] for p in primes), "packed point counts")
    require(packed_count(2, 2) == 0 and packed_count(2) == 4, "carry control")
    require(packed_count(13, constant=211) == 7 and packed_count(13) == 18,
            "model control")
    print("PASS: 152 packed counts with carry and wrong-model controls")
    require(len(a) == len(lo) == len(neg) == M, "length")
    require(all(l <= x <= -u for l, x, u in zip(lo, a, neg)), "reference audit")
    require(lo[2*887-1] == neg[2*887-1] == -1774, "missing double")
    require(lo[5*887-1] == -2661, "missing fifth multiple")
    require(lo[31**2-1] == -neg[31**2-1] == a[31**2-1], "known square")
    print("PASS: 5000 intervals, including large-prime multiples and known squares")
    print("PASS: 877 control", control[-1], "minimum after infinite tail", min(z)-10,
          "in units of 1/10000")
    # Replicate the constant suffix and show why a quadratic bound needs care.
    for bound, target in [(5000, 16835), (M*M, -333931490)]:
        tail = [-bound]*(M-1425)
        check = scores(a[:1425]+tail, [-x for x in a[:1425]]+tail)
        require(check[-1] == target, "constant suffix regression")
        print("suffix", bound, check)


if __name__ == "__main__":
    main()
