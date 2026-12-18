# How to count 35,075,443 pairs without listing them

For [501029.a1](https://www.lmfdb.org/EllipticCurve/Q/501029/a/1) the model is

$$
y^2+y=x^3+x^2-72x+210.
$$

The [trace theorem](Curve501029A1TraceTable.lean) identifies all 152 entries
through 881 with the coefficients defined by the actual curve. The theorem
has no modularity assumption. The order bound still needs the exact-level
witness and nine integer inequalities for the columns made from this table.

## A database question

Group the coordinates by the residue of their side of the equation.
For $p=5$ the frequencies are

| Residue | 0 | 1 | 2 | 3 | 4 |
| --- | ---: | ---: | ---: | ---: | ---: |
| Number of x values | 3 | 0 | 1 | 1 | 0 |
| Number of y values | 2 | 1 | 2 | 0 | 0 |
| Matching pairs | 6 | 0 | 2 | 0 | 0 |

Multiply each column, then sum. The eight matches give nine points after
including infinity. The trace is $5+1-9=-3$. Counting distinct common
residues would lose multiplicities. This is the
[equality join size](https://www.cslib.io/cslib-frontier/CslibFrontier/Computability/Streaming/JoinSize.html)
of two lists of keys.

## The digit that survives

The [general lemma](BSDEquiJoin.lean) works for two arbitrary finite types.
For a left key $u$ use $B^u$. For a right key $v\le k$ use $B^{k-v}$.
Multiply the sums. Equal keys land at exponent $k$. The digit at that
position counts matches when $B$ exceeds the total number of pairs.

The proof keeps the low part, the desired count and the high part separate.
For $n$ pairs the low part times $B$ is at most $n B^k$, and the match
count is at most $n$. Both estimates are needed. At $p=2$ all four pairs
match. In base four the desired digit would be zero.

This adapts [Kronecker substitution](https://flintlib.org/doc/algorithms/polynomials/kronecker.html).
Here $k=p-1$ and $B=2^{20}>881^2$. The input has $2p$ keys instead of
$p^2$ candidate pairs. The cost of big integer arithmetic grows with $p$.

## Two independent checks

The [table](Curve501029A1Counts.lean) splits the kernel computation
into individual rows and a sieve. Filtering the integers below 882 by
the primes through 29 yields exactly the row keys. The proof explicitly
keeps each small prime itself. It proves that every requested prime occurs.

Run `python -B check_501029_exhaustive.py` to check every pair directly.
The [Lean kernel](https://lean-lang.org/doc/reference/latest/ValidatingProofs/)
checks the packed computation independently. No external count is an axiom.

The remaining [score test](SERIES-ASSEMBLY.md) must use these same
coefficients. Even a successful test gives an upper bound under the
exact-level assumption. The two central vanishing identities are still open.
