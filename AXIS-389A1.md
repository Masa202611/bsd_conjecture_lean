# How 64 terms can certify a double zero

**Conditional result.** For 389a1, Lean reduces exact order two at the center
to two inputs. One supplies the modular form at the correct level. The
other connects that form to the series and coefficient bounds below.
[Read the final theorem](Curve389A1SeriesTest.lean) · [Modularity audit](EXACT-LEVEL.md)

![The decreasing 64-term polynomial lies below minus 0.04 at q equal to 0.4. A correction of at most 0.025 leaves the value negative.](figures/axis-margin.svg)

## Read the orange dot

Imagine a measurement that can shift up or down by 0.025. A reading
below −0.040 must still be negative after that shift. Here the shift
represents the infinitely many omitted terms.

The plotted polynomial P starts with $1-2q-2q^2+2q^3$. Its 64 integer
coefficients come from [point counts and recurrences](check_389a1_q_sign.py).
Lean verifies the following inequalities for the [explicit list](Curve389A1Polynomial.lean).

$$
P(2/5)<-1/25,\qquad P'(q)<-1/3\quad (0\le q\le 3/4).
$$

The slope bound covers every point between the plotted samples. In
[Horner's method](BSDHornerBound.lean), each step has the form $a+qv$.
If the current upper bound on $v$ is negative, the product is at most
zero. Otherwise multiply the bound by $3/4$. This gives a rational
upper bound for the whole interval.

## What remains to connect the curve

Write $q=\exp(-2\pi t)$ and $f(it)=qQ(q)$. The [series input](Curve389A1SeriesTest.lean)
requires this identity from $t=1/\sqrt{389}$ upwards, continuity of the real
function Q on the interval, and the two series identities

$$
Q(q)-P(q)=\sum_{n=65}^{\infty}a_n q^{n-1},
\qquad
Q'(q)-P'(q)=\sum_{n=65}^{\infty}(n-1)a_n q^{n-2}.
$$

The second identity is required in the interior. The remaining growth
condition is $|a_n|\le n^2$ for $n\ge65$. The first identity includes
the obligation to justify the 64 coefficients for the supplied form.
An independent point count agrees with the list. Formal identification
of those coefficients and verification of the full series input remain open.

Given these conditions, term number $n=65+j$ in either remainder is
bounded in absolute value by $(1/200)(4/5)^j$. The [geometric sum](BSDTail64.lean)
is $1/40$. The full Q therefore starts positive, is strictly decreasing,
and is already negative at $2/5$.

## How a sign fixes the order

1. For a normalized prime-level weight-two cusp form satisfying
   $a_{pn}=c a_n$, [averaging](BSDPrimeAverage.lean) keeps precisely the
   multiples of p. [Inversion](BSDPrimeInversion.lean) pairs the nonzero
   residue classes by negative reciprocal. The [trace to level one](BSDPrimeTrace.lean)
   vanishes, giving the [Fricke identity and the two signs](BSDPrimeFricke.lean).
2. The [fixed point](Curve389A1FixedSign.lean) of $t\mapsto1/(389t)$
   has q-coordinate between 1/2 and 3/4. The sign test forces a nonzero
   value there. Reflection with sign −1 would send this value to its
   negative at the very same point. Thus $c=1$.
3. The [functional equation](BSDPrimeFunctionalEquation.lean) implies
   [the parity law](BSDPrimeParity.lean) $c=(-1)^r$ for finite central
   order r. The [local correction](BSDSplitOrder.lean) preserves every
   zero multiplicity on the open right half-plane, so the law also
   applies to the [curve continuation](Curve389A1OrderTransfer.lean).
4. The [period calculation](Curve389A1SplitCentral.lean) gives a zero.
   The [Mellin moment argument](Curve389A1AxisOrder.lean) bounds its
   order by two using the sign change and its reflection. The only
   positive even possibility is two.

Even an upper bound of **three** suffices once the sign is positive.
[Lean proves this equivalence](Curve389A1Parity.lean). This result concerns
analytic order. Identifying the algebraic rank and proving the leading
coefficient formula require additional arguments.
