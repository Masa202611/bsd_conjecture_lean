# How much precision do the signs require?

For [501029.a1](https://www.lmfdb.org/EllipticCurve/Q/501029/a/1)
two different finite computations answer different questions. The first
can certify signs with a strict margin. The second illustrates why a
central zero can be difficult to distinguish from a nearby pair.

## Use a whole polynomial with uncertain coefficients

The five sign tests concern one polynomial
$P(x)=\sum_{n=1}^{5000} a_n x^{n-1}$ and its derivative.
Two integer lists bound the coefficients of $P$ and $-P$ from below.
Differentiation discards the constant term and multiplies by positive
indices, preserving both inequalities. This lets all nine windows start
Horner evaluation with zero. No bound on a discarded finite suffix is
required. The [infinite tail after term 5000](BSDTail5000.lean) still matters.

[Scores.margins](BSDHornerEnvelope.lean) proves this implication for
arbitrary integer lists satisfying the two comparisons and the nine
integer tests. It uses the real interval proof in [BSDFusedHorner](BSDFusedHorner.lean).

A tempting shortcut is to keep the first 1425 coefficients exact and
insert a constant lower bound on the rest. The last window then scores
16835 if we use −5000 for values. That requires a bound of 5000 on
the absolute coefficients. The previously proved quadratic estimate only
gives a uniform bound of 25000000 for these indices. Substituting this
weaker estimate changes the score to −333931490. The sign test fails.

### Counting fewer primes

Fix a prime cap $C$ with $C^2\ge5000$. Any index through 5000 divisible by
a prime $p>C$ has the form $pk$ with $k<p$ and $k\le C$. For a fixed
abscissa the equation $y^2+y=c$ admits at most two solutions. Indeed two
solutions satisfy $(y-z)(y+z+1)=0$. Tag the smaller representative in
each pair and give the other representative the opposite tag. A fixed
point needs just one tag. This works in characteristic two as well.

Thus the affine count is between zero and $2p$, and the good trace has
absolute value at most $p$. [The trace and coprime product lemmas](BSDTraceEnvelope.lean)
give the bound on coefficients of a form with the stated trace agreement
and Hecke properties,

$$
|a_{pk}|\le p |a_k|.
$$

For example, at cap 881 we do not need the exact trace at 887. The
coefficient at $5\cdot887$ lies between −2661 and 2661 since $a_5=-3$.
Indices with all prime factors at most 881 are computed by the good
Hecke recurrence, including repeated prime factors.

Run `python -B check_501029_envelope.py` from this directory.
The script independently audits the bounds against the full coefficient
generation. That audit uses additional primes. For the first 152 primes
it also packs the two residue histograms into integers in base $2^{20}$.
A residue $u$ on the cubic side contributes a unit at digit $u$, and a
residue $v$ on the other side contributes at digit $p-1-v$. Digit $p-1$
of the product counts exactly the matching pairs since no coefficient
exceeds $p^2$. Base four already loses the four solutions at $p=2$ to
a carry. Replacing 210 by 211 changes the count at 13 from 18 to 7.

| Prime cap | Last scaled lower bound | After deducting the infinite tail |
| --- | ---: | ---: |
| 877 | −1235 | −0.1245 |
| 881 | 926 | 0.0916 |

At cap 881 the nine lower bounds, in the order of the
[original windows](GRID-APPROXIMATION.md), are 208, 116, 30729, 68,
1626, 4834, 775607, 10360 and 926. The smallest remaining margin is
0.0058. This uses 152 prime counts and 44998 Horner steps. The earlier
compressed test uses 154 counts and 2100 steps. The gain here is the
simpler proof obligation at the price of longer integer computations.
Failure at 877 concerns this specific certificate.

## A finite resolution limit

[The model](BSDPhaseResolution.lean) has observations
$S_n=2+2r^n$ with $0\le r\le1$. For example, taking
$r=1/(1+\tau^4/4)$ gives the same attenuation for offsets
$\tau,-\tau,i\tau,-i\tau$ because fourth powers agree.
The loss from four satisfies

$$
0\le4-S_n\le2n(1-r)\le n\tau^4/2.
$$

For any finite horizon and any positive tolerance some $0<r<1$ fits
the constant signal four within that tolerance. If instead an observed
sequence differs from this model by an error tending to zero, it exceeds
three infinitely often exactly when $r=1$. Lean proves the finite
ambiguity, the first gap estimate and the conditional threshold theorem.

**Open inputs.** Identifying such observations with an expansion of the
actual completed L-function requires additional analytic estimates.
The model alone provides no zero locations. The concrete 5000 coefficient
bounds and score computations above are checked in Python. Constructing
them in Lean for the same form as the [series reduction](Curve501029A1Series.lean)
and proving the exact central vanishing conditions remain open here.
