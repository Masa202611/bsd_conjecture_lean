"""Reconstruct the Lean columns using only a capped dictionary of prime traces."""

from math import prod

from check_501029_envelope import M, envelope, packed_count, require, scores


def factors(n):
    d = 2
    while d*d <= n:
        if n % d == 0:
            j = 0
            while n % d == 0:
                n //= d
                j += 1
            yield d, j
        d += 1
    if n > 1:
        yield n, 1


def local_term(table, q, j):
    x, y = 1, table[q]
    for _ in range(1, j):
        x, y = y, table[q]*y - q*x
    return y if j else x


def columns(cap, table, n):
    def build(k):
        return prod(local_term(table, q, j) for q, j in factors(k))

    p = max((q for q, _ in factors(n)), default=0)
    if p <= cap:
        x = build(n)
        return x, -x
    require(p*(n//p) == n and n//p <= cap < p, "invalid split")
    r = p*abs(build(n//p))
    return -r, -r


def main():
    for cap in (71, 877, 881):
        require(M <= cap*cap, "insufficient cap")
        table = {p: p-packed_count(p) for p in range(2, cap+1)
                 if list(factors(p)) == [(p, 1)]}
        pairs = [columns(cap, table, n) for n in range(1, M+1)]
        low, neg = envelope(cap)
        require(pairs == list(zip(low, neg)), "independent construction disagrees")
        z = scores(*zip(*pairs))
        require((min(z) > 10) == (cap == 881), "score control")
        print("cap", cap, "primes", len(table), "minimum", min(z), "last", z[-1])
    require(columns(881, table, 1) == (1, -1), "empty product")
    require(columns(881, table, 4435) == (-2661, -2661), "missing prime")
    require(len(table) == 152, "prime count")
    require(sum(list(factors(n)) == [(n, 1)] for n in range(2, M+1)) == 669,
            "full prime count")
    print("PASS: three independent 5000-pair reconstructions")


if __name__ == "__main__":
    main()
