"""Construct symmetric log-grid approximants for 501029.a1 and 389.a1.

Python 3.10+, standard library. All enclosures and the fourth differences
use integers. The only floating point operations are in display formatting.
Inputs for the modular interpretation are stated in GRID-APPROXIMATION.md.
"""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import accumulate
from math import factorial, isqrt
from check_501029_signs import coefficients as large_coeffs
from check_389a1_q_sign import coefficients as small_coeffs

S = 10**52


def check(ok, msg):
    if not ok:
        raise ArithmeticError(msg)


def ceil(a, b):
    return -((-a) // b)


def atan_inv(n):
    # Consecutive even and odd length partial sums bracket atan(1/n).
    lo = sum(Q((-1)**i, (2*i+1)*n**(2*i+1)) for i in range(48))
    return lo, lo + Q(1, 97*n**97)


def pi_bounds():
    a, b = atan_inv(5)
    c, d = atan_inv(239)
    return int(S*(16*a-4*d)), int(S*(16*b-4*c))+1


PI, PI_UP = pi_bounds()


@lru_cache(None)
def exp_pos(x):
    """Enclose S*exp(x/S) for an integer x >= 0."""
    check(x >= 0, "negative argument")
    scale = 1
    while x > scale*S:
        scale *= 2
    # For y in [0,1], the tail after degree 56 is <= 2/57!.
    lo = hi = S
    for k in range(56, 0, -1):
        lo = S + lo*x//(scale*S*k)
        hi = S + ceil(hi*x, scale*S*k)
    hi += ceil(2*S, factorial(57))
    while scale > 1:
        lo, hi = lo*lo//S, ceil(hi*hi, S)
        scale //= 2
    return lo, hi


def mul(lo, hi, l, r):
    """Outward product in units of S when the second factor is nonnegative."""
    return lo*(l if lo >= 0 else r)//S, ceil(hi*(r if hi >= 0 else l), S)


@lru_cache(None)
def point(n, x):
    """Bounds for t = exp(x)/sqrt(n), q = exp(-2*pi*t), x >= 0."""
    d = isqrt(n*S*S)
    tl = exp_pos(int(x*S))[0]*S//(d+1)
    th = ceil(exp_pos(ceil(x.numerator*S, x.denominator))[1]*S, d)
    ql = S*S//exp_pos(ceil(2*PI_UP*th, S))[1]
    qh = ceil(S*S, exp_pos(2*PI*tl//S)[0])
    return tl, th, ql, qh


def tail_bound(first, q):
    """Upper bound in units of S on sum n^2 (q/S)^n from first."""
    gap = S*first**2 - q*(first+1)**2
    check(gap > 0, "tail ratio")
    power, v, e = S, q, first
    while e:
        if e % 2:
            power = ceil(power*v, S)
        e //= 2
        v = ceil(v*v, S)
    return ceil(first**4 * power * S, gap)


class Kernel:
    def __init__(self, n, coeffs):
        self.n, self.coeffs = n, coeffs
        check(n in (389, 501029) and len(coeffs) < n, "level")
        check(coeffs[1] == 1, "normalization")

    @lru_cache(None)
    def enclose(self, left, right):
        """Enclose F(x) = t f(it) on one entire positive log cell."""
        tl, _, _, qh = point(self.n, left)
        _, th, ql, _ = point(self.n, right)
        end = len(self.coeffs)
        # Choose a shorter prefix on cells with fast decay.
        for cutoff in (24, 96, 384, 1536, 5000):
            if cutoff >= end:
                break
            if S*cutoff**2 > qh*(cutoff+1)**2 and tail_bound(cutoff, qh) < 10**8:
                end = cutoff
                break
        err = tail_bound(end, qh)
        lo = hi = 0
        for j in range(end-1, 0, -1):
            b = S*self.coeffs[j]
            lo, hi = mul(lo+b, hi+b, ql, qh)
        return mul(lo-err, hi+err, tl, th)

    def sample(self, x):
        l, r = self.enclose(x, x)
        return (l+r)//2


def primitive(data, order=4):
    """Invert (1-shift)^order with zero padding. Detect a boundary defect."""
    out = list(data)
    for _ in range(order):
        out = list(accumulate(out))
        check(out.pop() == 0, "nonzero boundary after integration")
    test = out
    for _ in range(order):
        test = [b-a for a, b in zip([0]+test, test+[0])]
    check(test == data, "round trip")
    return out


def construct(f, m):
    """Mesh 1/m on [-10,10], including half a cell past each endpoint."""
    edge = 10*m
    values = [f.sample(Q(k, m)) for k in range(edge+1)]
    total = values[0] + 2*sum(values[1:])
    second = 2*sum(k*k*y for k, y in enumerate(values))
    # Common denominator S*m^2. Anchors sit at log positions 0 and +/-1.
    data = [y*m*m for y in values]
    data[0] -= total*m*m - second
    data[m] -= second//2
    symmetric = data[:0:-1]+data
    source = primitive(symmetric)
    den = S*m*m
    check(len(source) == 2*edge-3, "support")
    correction = Q(abs(total*m*m-second)+abs(second), den*m)
    return data, den, source, Q(total, S*m), Q(second, den*m), correction


def residual(f, m, data, den):
    # In log coordinates the measure is dx. Evenness pairs the two sides.
    # The mean of log(t)^2 at +/-x is log(sqrt(n))^2 + x^2.
    log_cap = 7 if f.n == 501029 else 3
    check(exp_pos(log_cap*S)[0]**2 > f.n*S*S, "log cap")
    err0 = err2 = 0
    for k, value in enumerate(data):
        a = max(0, 2*k-1)
        b = 2*k+1
        lo, hi = f.enclose(Q(a, 2*m), Q(b, 2*m))
        error = max(abs(value-lo*m*m), abs(value-hi*m*m))
        err0 += error*(b-a)
        err2 += error*(b-a)*((2*m*log_cap)**2+b*b)
    # At the outer boundary t>30, q<1/10. Then |f(it)| <= 2 exp(-6t)
    # by sum n^2 q^n = q(1+q)/(1-q)^3. For t>=30, log(t)^2 <= exp(2t).
    # The reflected log-weight is bounded using (log(t)+log(n))^2 <=
    # (t+14)^2 <= 4*exp(2t). Both tails together cost <= 2 exp(-120).
    check(point(f.n, Q(10))[0] > 30*S and PI > 3*S, "tail endpoint")
    outside = Q(2*S, exp_pos(120*S)[0])
    return Q(err0, den*m)+outside, Q(err2, den*m*(2*m)**2)+outside


def interpolate(data, den, m, x, d=16):
    """Cardinal local polynomial with zero padding, at any rational x."""
    y = m*Q(x)
    k = y.numerator // y.denominator
    weights = range(k-d+1, k+d+1)
    result = Q(0)
    for i in weights:
        if abs(i) >= len(data):
            continue
        term = Q(data[abs(i)], den)
        for j in weights:
            if i != j:
                term *= (y-j)/(i-j)
        result += term
    return result


def polynomial_bounds(f, m, data, den, d=16):
    """Continuous weighted L1 bounds under the strip assumptions in the note.

    Return bounds for both the uncorrected and the corrected interpolant.
    """
    check(m >= d >= 2, "width")
    check(point(f.n, Q(10))[0] > 30*S and PI > 3*S, "outer tail")
    check(f.n < 708**2 and exp_pos(7*S)[0] > 708*S, "strip constants")
    # Holomorphic strip |Im z|<=1, uniform modulus <40000.
    rem = Q(40000 * factorial(d)**2, m**(2*d))
    # Bound sum |L_i| using products of all node distances except one.
    amp = Q(factorial(d)**2 * 2**(2*d-1), factorial(2*d-1))
    outside_node = Q(2*S, exp_pos(150*S)[0])
    tail = Q(2*S, exp_pos(120*S)[0])
    raw = adj = 0
    for k, val in enumerate(data):
        lo, hi = f.enclose(Q(k, m), Q(k, m))
        raw = max(raw, ceil(hi-lo, 2))
        adj = max(adj, abs(val-lo*m*m), abs(val-hi*m*m))
    def errors(node):
        uniform = rem + amp*max(node, outside_node)
        # The support lies inside [-11,11] and |log t| <= 18 there.
        return 22*uniform+tail, 22*18**2*uniform+tail
    return errors(Q(raw, S)), errors(Q(adj, den))


def report():
    for f in (Kernel(501029, large_coeffs(12000)), Kernel(389, small_coeffs(320))):
        print("level mesh signed_M0 signed_centered_M2 correction_L1 upper_L1 upper_log2")
        for m in (2, 4, 8, 16, 32, 64, 128):
            data, den, source, z, b, cost = construct(f, m)
            upper = residual(f, m, data, den)
            if m >= 16:
                raw, adj = polynomial_bounds(f, m, data, den)
                check(interpolate(data, den, m, 1) == Q(data[m], den), "interpolation")
                print("poly raw and corrected", *(f"{float(x):.7g}" for x in (*raw, *adj)))
                if m == 128 and f.n == 501029:
                    check(adj[1] < Q(6, 10**33), "log-square budget")
                if m == 128 and f.n == 389:
                    check(Q(24169, 100000) < b-raw[1] and b+raw[1] < Q(24171, 100000),
                          "second moment control")
            print(f.n, m, *(f"{float(x):.7g}" for x in (z, b, cost, *upper)), flush=True)
        if f.n == 389:
            check(cost > Q(1, 10), "missed order-two control")
        else:
            check(cost < Q(1, 10**12), "unexpected correction")
        # A single altered weight destroys the boundary identity.
        wrong = data[:0:-1]+data
        wrong[0] += 1
        try:
            primitive(wrong)
        except ArithmeticError:
            pass
        else:
            raise ArithmeticError("corrupted grid accepted")


if __name__ == "__main__":
    report()
