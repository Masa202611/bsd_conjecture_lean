# Reading coefficients from the cusp

The [formal series](ElevenA1EtaCoefficient.lean) now has an analytic interpretation throughout the upper half-plane. For `q=exp(2π i z)` and `Im z>0`, Lean verifies

$$
\sum_{d\ge0}[X^d]F(X)q^d=\eta(z)^2\eta(11z)^2.
$$

## Why the limit works

Stabilization alone can lose information. For `P_n(X)=2ⁿXⁿ` every fixed coefficient eventually vanishes, yet `P_n(1/2)=1`. The missing control is a bound on the moving tail.

Choose `|q|<R<1`. Multiplying by `1-Xᵏ` increases a uniform bound on `|c_d|Rᵈ` by at most a factor `1+Rᵏ`. For two squared blocks of spacings 1 and any positive integer `r`, the products of these factors stay bounded. Thus a single summable sequence `C(|q|/R)ᵈ` dominates every truncation. [The limit proof](BSDEtaLimit.lean) uses this estimate to exchange summation and the limit. The identification with two Dedekind eta factors uses `r=11`, where the leading power is exactly one.

## Why the first coefficient matters

![The twelve roots of unity around a circle. The first coefficient selects the green point at one.](figures/directions.svg)

Imagine turning a dial through twelve times its original angle. All twelve
marked positions now point right. Knowing the final direction alone cannot
tell you where the dial started.

For a normalized weight-two cusp form `f` at level 11, put
`g(z)=η(z)²η(11z)²`. The dial represents the ratio `f/g`.
Lean now proves that `(f/g)¹²` is a holomorphic modular form of weight zero, so it is constant.
Both functions begin with the same term, so this constant must be one.
The ratio now has only twelve possible values. Continuity on the connected
upper half-plane prevents it from switching between them. Its limit selects
the rightmost point, which means `f=g` everywhere.

### Zooming in on the first term

![The eta product divided by its first term rises from 40.5 percent at height 0.2 to 98.7 percent at height 0.8.](figures/eta-ratio.svg)

Here the horizontal coordinate is height `y` in `z=iy`. The vertical
coordinate shows `g(iy)/q`, where `q=exp(-2π y)`. The graph shows
the eta product alone. It makes no assumption about an unknown curve form.
The [plot script](plot_observation_limits.py) evaluates 64 factors per block.
Doubling that cutoff changes the plotted values by less than `10⁻¹²`
at the 1,101 grid points in floating-point arithmetic. This is a numerical
cross-check. The [Lean argument](ElevenA1WeightZero.lean) uses the convergent
series to establish the limit.

### Why the other cusp matters

![Inversion pairs heights 1, 2 and 4 with 1, one half and one quarter.](figures/cusp-inversion.svg)

The two scales show the same trip in different coordinates. A point going
up the left axis approaches zero on the right. This picture shows the
imaginary axis. The proof controls the full upper half-plane near the cusp.

Write `Sz = −1/z` and let `f|₂ S` denote the weight-two transform.
The [change of coordinates](ElevenA1RatioCharts.lean) gives

$$
R(z)=\frac{f(z)^{12}}{\Delta(z)\Delta(11z)}.
$$

After inversion this becomes

$$
R(Sz)=\left(11\frac{(f\vert_2 S)(z)}{g(z/11)}\right)^{12}.
$$

In the new coordinate the numerator and denominator can both be divided by
the same small quantity, `exp(2π i z/11)`. The numerator then has a finite
limit and the denominator tends to one. This proves boundedness at zero.

The [scaling argument](BSDLevelScaling.lean) and [chart limits](BSDCuspCharts.lean)
work at any positive integral level. The [two-chart criterion](BSDPrimeCuspCover.lean)
uses primality of the level. The [level-11 proof](ElevenA1NormalizedCusp.lean)
combines them with holomorphy to obtain equality in every degree, including
coefficient 11. It applies to any normalized weight-two cusp form at this level.

### Why replacing 11 with 389 fails

Imagine dividing two shrinking lengths. At level 11 both shrink like
`|q|¹²`, so their ratio tends to one. At level 389 the denominator
shrinks like `|q|³⁹⁰`. Each tenfold decrease in `|q|` increases the
leading approximation to the ratio's magnitude by a factor of `10³⁷⁸`.

The [order obstruction](BSDDiscriminantObstruction.lean) proves that whenever
`f/q → 1` and `N>11`, the quotient `f¹²/(Δ(z)Δ(Nz))` is
unbounded at infinity. This test rules out the same boundedness argument
before any computation at the second cusp. It says nothing about the rank
of a curve at level 389. A different comparison would need to account for
the excess vanishing at infinity and still control poles everywhere else.

### Can we move vanishing from one cusp to the other?

Think of two scales. A copy of `Δ(z)` adds one unit on the left and
`p` on the right. A copy of `Δ(pz)` reverses the loads. Every copy adds
the same total, so redistributing the copies can never lower that total.

For a weight-two form with orders `m` and `n`, compare its power
`6(a+b)` with `Δ(z)ᵃ Δ(pz)ᵇ`. In the two local coordinates the order
constraints are

$$
a+pb\le 6(a+b)m,\qquad pa+b\le 6(a+b)n.
$$

The [allocation theorem](BSDCuspBalance.lean) proves that these constraints
require `p+1 ≤ 6(m+n)`. For `p ≥ 6` and `n = 1` this is also sufficient.
Choose five copies of the first factor and `p−6` of the second.

| Level | First copies | Second copies | Minimum order at infinity if the other order is 1 |
| --- | --- | --- | --- |
| 11 | 5 | 5 | 1 |
| 37 | 5 | 31 | 6 |
| 389 | 5 | 383 | 64 |

At level 389, agreement through coefficient 63 makes the **difference**
vanish to order at least 64. At this threshold both inequalities can be
equalities. This gives boundedness and leaves open the value of the constant.
The [weighted discriminant proof](BSDWeightedDelta.lean) computes the
leading term at infinity and proves that replacing `z` by `−1/(pz)`
exchanges the two exponents after the transformation factors are removed.
The [two bounds](BSDWeightedBounds.lean) follow when the numerator divided
by the indicated powers of the local parameter has finite limits in both
coordinates, with the transformation factor removed at zero.

### How many coefficients force equality?

The [comparison proof](BSDPrimeComparison.lean) now derives the bound at
zero directly for a weight-two cusp form. It also proves invariance and
holomorphy. At infinity, one extra order of vanishing forces the quotient
to tend to zero. A constant with that limit vanishes everywhere.

For any prime level `p ≥ 7`, the [general theorem](BSDPrimeDetermination.lean)
proves that two weight-two cusp forms are equal if their first
`floor((p−5)/6)` positive-index coefficients agree. The guaranteed zero at
the other cusp saves one coefficient in the count. At level 11 the test
uses only the first coefficient. At level 389 it uses 64. Agreement through
64 means the difference starts at degree 65 or later, strictly beyond 64.
These are sufficient bounds. Minimality is a separate question.

![At level 389, 64 circles separate into a fixed first coefficient, 18 prime indices and 45 composite indices.](figures/prime-grid.svg)

Under normalization, multiplicativity on coprime inputs and the good
prime-power recurrence below the level, [only the blue indices need
comparison](BSDPrimeHeckeTest.lean). For example, the coefficient at 6
is the product of those at 2 and 3. The coefficient at 4 is the square of
the one at 2 minus 2. The 18 prime indices suffice to compare **two
forms already known to belong to the space**. A table of 18 point counts
alone cannot prove that a curve is modular.

The [trace comparison](BSDTraceDetermination.lean) makes the distinction
precise. Given an independent exact-level witness for 389a1, any candidate
in this space satisfying those Hecke conditions and the 18 trace equations
agrees with the curve at every good prime. The proof compares two forms
and then transfers the witness's full set of trace identities.

For 389a1, [the central-value argument](Curve389A1ExactCentral.lean)
uses the point count at 2 to obtain the coefficient −2 and the Hecke
equation. Given an exact-level witness, it proves the resulting form has
central L-value zero. The [split Euler factor](SPLIT-CENTRAL.md) now transfers this zero to the curve under the same witness. The exact order remains open.

## What can an imperfect observation determine?

Let `D=f-g` be the difference of two convergent expansions at the same cusp. If their coefficients agree below degree `n`, then

$$
\lim_{\operatorname{Im} z\to\infty}\frac{D(z)}{q^n}=a_n-b_n.
$$

The [recovery theorem](BSDCuspRecovery.lean) works along any sequence approaching this cusp. It identifies the exact accuracy needed, independently of the spacing of observations.

$$
a_j=b_j\quad(0\le j\le N)\qquad\Longleftrightarrow\qquad D(z_k)/q(z_k)^N\longrightarrow 0.
$$

This equivalence becomes useful when an independent estimate on the functions is available. Inferring the error bound from the desired coefficient identities would be circular.

| Evidence along the sequence | Conclusion for general convergent expansions |
| --- | --- |
| `D=o(q¹¹)` | Agreement through degree 11 |
| `D=O(q¹¹)` | Degree 11 can differ. Take `D=q¹¹`. |
| `D=o(q¹¹)` alone | Degree 12 can differ. Take `D=q¹²`. |
| Exact agreement eventually | Agreement in all degrees |

These boundary examples are elementary checks outside the Lean audit. They concern unrestricted expansions. Extra modular constraints may make fewer observations sufficient. A finite numerical table cannot establish the asymptotic hypothesis.

```mermaid
flowchart TD
  A["Formal product"] --> B["Convergent eta expansion · proved"]
  B --> C["Lean · coefficient at 11 equals one"]
  D["Lean · normalized level-11 form equals eta product"] --> C
  D --> E["Lean · identify the imaginary-axis trace"]
  C --> H["All curve coefficients"]
  F["Open · exact-level arithmetic witness for the curve"] --> H
  H --> R["Conditional rank equality"]
  E --> R
```

[The arithmetic reduction](ElevenA1ArithmeticInput.lean) proves semistability
of the integral model and matches its good reduction counts. Its rank theorem
still assumes an exact-level witness, including a normalized form with
multiplicativity, prime-power recurrences and good-prime traces. The earlier
[sample-based comparison](ElevenA1CuspRecovery.lean) is an alternative route.
The normalized-form proof needs no samples. The [exact-level audit](EXACT-LEVEL.md)
explains which part of the external modularity proof still needs verification.
