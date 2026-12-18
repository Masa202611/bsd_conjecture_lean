# How much does a fourth difference cost?

Start with the wave $F(x)=t f(it)$, where $t=e^x/\sqrt N$. A horizontal
translation on this plot corresponds to a change of scale on the positive
axis. The Jacobian is essential since $dt=t\,dx$.

**Question.** Can we reproduce this wave with fourth differences while
making the weighted integral of the error arbitrarily small? A finite
construction gives the following comparison. Each number is rounded for display.

| Level | Raw centered second sum | Correction cost | Upper bound for corrected log-square error |
| --- | ---: | ---: | ---: |
| 501029 | 3.50e-49 | 1.41e-48 | 5.67e-33 |
| 389 | 0.241698 | 0.483396 | 2.53e7 (very loose) |

These are **conditional numerical estimates at mesh 1/128**. The analytic
estimates below are paper arguments. Lean verifies the algebra of the
construction independently of the numeric data. The bound for 389 is too
loose to infer anything by itself. The raw second sum provides a separate test.

## Three changes to the samples

For step $1/m$ sample the nonnegative half of the axis through $x=10$
and reflect. Let $w_k$ be the uncorrected ordinates and put

$$
A=\frac1m\sum_k w_k,\qquad B=\frac1m\sum_k (k/m)^2 w_k.
$$

Subtract $m(A-B)$ at the origin and $mB/2$ at each of the two sites
$x=\pm1$. The changes cost $|A-B|+|B|$ in the discrete integral norm.
The mass and centered second sum now vanish exactly. Reflection cancels
the first and third sums. The correction forces these conditions on the
new samples only.

[The anchored primitive](BSDGridPrimitive.lean) and
[its synthesis](BSDGridSynthesis.lean) give a fourth difference for arbitrary
complex weights. Use $u=-1/m$, positive indices $1,\ldots,10m$ and
$b(t)=B_*(m\log(t\sqrt N))/t$ for $t>0$, zero elsewhere, with $B_*$
the cardinal interpolation function below. The atom at $k$ becomes
$B_*(mx-k)/t$. [Regularity](BSDGridRegular.lean) passes from a continuous
compactly supported atom away from zero to its primitive.
[The general identity](BSDGridAnyOrder.lean) works for any order and
records the boundary correction explicitly, without requiring reflection.
It gives no estimate on the size of that correction.

## Numerical inputs and error budget

Run `python -B check_scale_grid.py` with Python 3.10 or later.
The script forms 12,000 coefficients for
[501029.a1](https://www.lmfdb.org/EllipticCurve/Q/501029/a/1)
and 320 for [389.a1](https://www.lmfdb.org/EllipticCurve/Q/389/a/1).
Assume the computed coefficients agree with the normalized form, all
coefficients satisfy $|a_n|\le n^2$, and the weight-two transformation
gives $F(-x)=F(x)$ with real values on the real axis.
See the [level 501029 newform](https://www.lmfdb.org/ModularForm/GL2/Q/holomorphic/501029/2/a/a/).
The script brackets $\pi$ by the alternating series in Machin's formula,
bounds exponentials by range reduction and outward rounding, and uses a
geometric tail for the series. It checks exact recovery by four cumulative
sums followed by four differences, including the two boundaries. Changing
one endpoint by one integer unit must fail.

For $|\Im z|\le1$, use reflection and write $t=e^{\Re z}/\sqrt N\ge1/708$.
The series converges locally uniformly on $|\Im z|<\pi/2$ and the real
reflection extends there by the identity theorem. With $q_0=e^{-3t}$,

$$
|F(z)|\le t\frac{q_0(1+q_0)}{(1-q_0)^3}
\le \frac23(1+708/3)^2 <40000 .
$$

Here $\cos(1)\ge1/2$ and $t/(e^{3t}-1)\le1/3$. Cauchy's estimate on
radius-one disks bounds $|F^{(32)}|/32!$ by 40000.

For $d=16$, interpolate in each grid cell $[k,k+1]$ in the coordinate
$y=mx$ using nodes $k-d+1,\ldots,k+d$. Consecutive polynomials agree
at the shared endpoint. Set the missing samples to zero. This local rule
is translation invariant, with continuous basis $B_*$ supported on
$[-d,d]$. The [Lagrange remainder](https://dlmf.nist.gov/3.3) uses a
product of distances bounded by $(d!)^2/m^{2d}$. In grid units each side
contributes upper bounds $1,\ldots,d$. Omitting one of these factors
still leaves a product bounded by $(d!)^2$. The denominators are
$j!(2d-1-j)!$. Thus for maximum nodal error $\eta$ the uniform error is at most

$$
40000\frac{(d!)^2}{m^{2d}}+
\eta\frac{(d!)^2\,2^{2d-1}}{(2d-1)!}.
$$

Use the worst distance to either endpoint of every sample enclosure.
Outside $|x|\le10$ the reflected height exceeds 30, so
$|F|\le 2t e^{-6t}\le2e^{-150}$. Include this in $\eta$.
For $m\ge16$ the interpolant vanishes beyond $|x|=11$, and inside this
interval $|\log t|\le18$. Multiply the uniform bound by 22 or by
$22\cdot18^2$. Add $2e^{-120}$ for the two tails in either case, since
both log-square weights are bounded by $(t+14)^2\le4e^{2t}$ on the
positive half of the tail and $dx=dt/t$.

**Control.** For $r=0,1,2$, interpolating the polynomial $(y-k)^r$ in
the node variable $k$ at $y$ gives
$\sum_k (y-k)^r B_*(y-k)=\mathbf1_{r=0}$. Integrate over one unit cell.
The zeroth moment of the basis is one and the next two vanish. Hence the
raw interpolant has centered second integral exactly $B$. Evenness makes
the log-square error dominate the centered second error after pairing
$x$ and $-x$. For level 389 the raw bound therefore places the target
second integral strictly between 0.24169 and 0.24171 under the assumptions.

**Limit of this experiment.** The window, precision and prefix are finite.
Refining the mesh alone cannot remove a nonzero target moment. An
independent bound forcing vanishing correction as all parameters vary
is still missing. See [the approximation criterion](SCALE-DIFFERENCES.md).

## A separate test for the upper bound

Run `python -B check_501029_fused.py`. Keep the original polynomial of
5,000 terms. For the signed value or slope ($d=0$ or $1$), truncate at
$K$, let $m=K+1$, and set $\rho=R((m+1)/m)^{1+d}$ with $R$ the real
right endpoint. The checked finite bound $|a_n|\le n$ through 5000 gives
the initial lower bound $-\lceil 10^4 m^{1+d}/(1-\rho)\rceil$ on the
scaled suffix for $\rho<1$. Horner multiplication applies each power of
the actual variable to this bound. For a negative accumulator use the
right endpoint and always round down. The [real interval proof](BSDFusedHorner.lean)
allows coefficient-wise lower estimates.

| Endpoints in thousandths | Test | Last term | Scaled lower bound |
| --- | --- | ---: | ---: |
| 0–360 | +P | 6 | 208 |
| 360–380 | +P | 9 | 86 |
| 380–400 | −P′ | 5 | 13849 |
| 400–540 | −P | 20 | 68 |
| 540–880 | −P | 44 | 402 |
| 880–930 | −P | 108 | 400 |
| 930–950 | +P′ | 162 | 20025 |
| 950–975 | +P | 323 | 79 |
| 975–992 | +P | 1425 | 84 |

The compressed calculation uses 154 primes through 887 and 2,100 updates.
For later primes in the last window substitute $-n$ for the signed
coefficient. Every composite through 1425 uses only smaller factors
at most 712. The script separately regenerates the full 5,000 terms to
audit the compression. Deducting 0.001 for the infinite tail leaves at
least 0.0058. Stopping at 883 gives −0.2036 in the last window after
deduction. That failure concerns the certificate alone.

[Nine real windows](Curve501029A1Windows.lean) imply the five margins in Lean.
[The grid criterion](BSDGridBounds.lean) packages a corrected grid as a weighted
approximant given integrability of the target and a bound on the residual.
[The series construction](SERIES-ASSEMBLY.md) now supplies the identities
under the exact-level hypothesis. The concrete finite inputs still require
verification in Lean. For the arithmetic route, the point
$(5,0)$ and the two good reduction counts 9 and 13 exclude rational
torsion by prime-to-characteristic injection. The rank-zero implication
in [Wiles, section 2](https://www.claymath.org/wp-content/uploads/2022/05/birchswin.pdf#page=4)
then gives the central zero for the curve. Transferring this argument to
the same Lean L-function and proving the second derivative vanishes are
separate obligations. See [the order reduction](ORDER-501029.md).
