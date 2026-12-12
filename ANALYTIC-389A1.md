# A rank-two checkpoint for 389a1

The curve $y^2+y=x^3+x^2-2x$ has conductor 389 and known algebraic and analytic rank two. This case study checks parts of the classical argument in Lean and makes the remaining inputs explicit. [Curve data](https://www.lmfdb.org/EllipticCurve/Q/389a1/) · [Newform data](https://www.lmfdb.org/ModularForm/GL2/Q/holomorphic/389/2/a/a/)

| Question | Evidence in this repository |
| --- | --- |
| Where does $a_2=-2$ come from? | Lean counts five points over $\mathbb F_2$ on the model's reduction. [Local calculation](Curve389A1Local.lean) |
| What forces the central period to vanish? | Lean checks a finite integer identity of Manin and Hecke rows. A primitive of a Hecke eigenfunction supplies the endpoint relations once its vertical cusp limits and edge pairing are given. [Integer certificate](Curve389A1PeriodCertificate.lean) · [Cusp-limit proof](Curve389A1CuspLimits.lean) |
| Why can the analytic rank be at most two? | Exact rational arithmetic checks that the normalized $q$-series quotient crosses zero once on the relevant half of the imaginary axis. The [64-term Lean proof](AXIS-389A1.md) derives the sign and Fricke identity from the series conditions. [Arithmetic check](check_389a1_q_sign.py) · [Upper-bound theorem](Curve389A1MellinBound.lean) |

## What the exact-level hypothesis gives

With an independent witness for the integral model, [Lean derives](Curve389A1ExactCentral.lean) the level 389 and the Hecke equation at 2. It proves central vanishing for the form. [The finite test](BSDTraceDetermination.lean) can identify any other candidate satisfying the stated Hecke conditions from 18 prime traces. The [Euler correction](SPLIT-CENTRAL.md) proves positive finite order at the center for the curve under the same hypothesis, without a comparison of the two coefficients at 389. Lean also proves that the correction preserves the exact order. To conclude order two, [the interval argument](Curve389A1SeriesTest.lean) still requires a series representation, continuity, coefficient growth and the two remainder identities.

## An integer certificate for central vanishing

Each Manin symbol encodes an oriented path between rational cusps. A period records the integral along that path. Relations describe changes of path under modular symmetries and Hecke operators. The central symbol $e_{389}$ represents $\{0,\infty\}$, and the relevant Hecke relation is $T_2+2$ because the target eigenvalue is $a_2=-2$. [Modular symbols and Hecke action](https://wstein.org/books/modform/modform/weight_two.html)

```mermaid
flowchart LR
    P["Python finds 378 rational weights"] --> W["Clear denominators<br/>Integer weights"]
    R["Lean constructs Manin and Hecke rows"] --> C["Lean checks the integer sum"]
    W --> C
    C --> E["290 × the central symbol"]
    E --> V["Central period is zero<br/>if the pairing kills the relation rows"]
```

Let $R_j$ be the computed relation rows and $m_j$ the integer weights. Lean's kernel checks

$$
\sum_{j=1}^{378}m_jR_j=290e_{389}.
$$

The declaration `winding_certificate` has no axiom dependencies. If a characteristic-zero period pairing vanishes on every row, applying it to the identity gives $290\,\operatorname{period}(e_{389})=0$. The three $T_2$ paths are evaluated as differences of endpoint potentials. A separate Python control at level 11 retains a nonzero winding symbol. [Checker](SparsePeriodCertificate.lean) · [Verified consequence](Curve389A1HeckePeriods.lean) · [Independent rational calculation](check_389a1_central_vanishing.py)

A reversal contributes opposite endpoint differences, and the three sides of a triangle telescope:

$$
(P(v)-P(u))+(P(w)-P(v))+(P(u)-P(w))=0.
$$

Lean identifies those two patterns in the computed Manin rows at level 389. It uses a period pairing compatible with oriented edges and a potential invariant under changes of homogeneous cusp representative. [Manin rows from endpoint differences](Curve389A1ManinPeriods.lean)

## How a Hecke equation controls the endpoint values

Suppose `f` satisfies the weight-two equation $T_2 f=-2f$ and $P'=f$ in the upper half-plane. The chain rule gives

$$
\frac{d}{dz}\left(2P(z)+P(2z)+P(z/2)+P((z+1)/2)\right)
=2f(z)+2f(2z)+\tfrac12 f(z/2)+\tfrac12 f((z+1)/2)=0.
$$

The expression in parentheses is therefore constant. At a finite cusp $a/c$, approach along the vertical line with real part $a/c$. At infinity, use the common limit along vertical lines with any fixed real part. The three affine maps send vertical lines to vertical lines, with finite endpoint coordinates $(2a,c)$, $(a,2c)$, and $(a+c,2c)$ in homogeneous notation. The same formulas preserve the cusp at infinity. Taking limits gives the same weighted sum at every cusp. [Chain rule and limits](Curve389A1HeckePrimitive.lean) · [Affine maps at cusps](Curve389A1CuspLimits.lean) · [Weight-two Hecke formula](https://wstein.org/books/modform/modform/weight_two.html#hecke-operators)

```mermaid
flowchart LR
    E["Hecke equation for f<br/>and primitive P"] --> C["Four-term sum of P<br/>is constant"]
    V["Vertical cusp limits<br/>assumed for P"] --> S["Same weighted sum<br/>at both ends of an edge"]
    C --> S
    S --> H["Subtract the endpoint sums<br/>Each Hecke period is zero"]
    B["Compatible edge periods<br/>assumed"] --> H
    B --> M
    M["Manin edge relations<br/>and integer certificate"] --> W["Central period is zero"]
    H --> W
```

Uniqueness of the limits also shows that two homogeneous representatives of a cusp give the same value. The resulting theorem derives the equality of the endpoint values at $0$ and $\infty$ from the analytic Hecke equation, the vertical limits and the compatibility of the period pairing with the labeled edges.

## Obtaining a finite cusp limit from a convergent integral

For a determinant-one matrix with entries $a,b,c,d$ and $c\ne0$, write $\gamma(z)=(az+b)/(cz+d)$. Its action on the vertical line above $-d/c$ is

$$
\gamma\left(-\frac{d}{c}+iy\right)=\frac{a}{c}+\frac{i}{c^2y}\qquad(y>0).
$$

As $y$ increases, the transformed point moves down toward $a/c$. If $P'=f$, the derivative of $P(\gamma(z))$ along the vertical line is $i f(\gamma(z))/(cz+d)^2$. The fundamental theorem of calculus expresses the endpoint value as the primitive's value at height one plus the integral of that derivative from $1$ to $\infty$. Lean proves convergence from absolute integrability and proves that exponential decay of the continuous integrand suffices. [Lean proof](Curve389A1CuspIntegral.lean)

```mermaid
flowchart LR
    R["Ray above −d/c<br/>Height y tends to infinity"] -->|"Determinant-one cusp chart"| C["Approach above a/c<br/>Height 1/(c²y) tends to zero"]
    D["Exponential decay<br/>of the translated cusp form"] --> I["Absolutely convergent<br/>tail integral"]
    I --> L["Primitive has<br/>a finite cusp limit"]
    C --> L
```

For a weight-two cusp form of an arithmetic group, Lean identifies the transformed derivative with $i$ times its slash translate, the cusp form written in the new coordinates. Mathlib gives exponential decay for that translate at infinity. This proves existence of the finite cusp limit for a primitive, including the cusp $0$ in the winding period. [Cusp-form limit theorem](Curve389A1CuspFormLimits.lean) · [Mathlib exponential estimate](https://leanprover-community.github.io/mathlib4_docs/Mathlib/NumberTheory/ModularForms/QExpansion.html#CuspFormClass.exp_decay_atImInfty%27)

## Why vertical lines share a limit at infinity

Absolute integrability along the imaginary axis gives one reference limit. At height $y$, join $iy$ to $x+iy$ by the horizontal segment $s\mapsto sx+iy$, $0\le s\le1$. Its length is $|x|$. The cusp-form bound is uniform in the real part, so for sufficiently large $y$,

$$
\left|P(x+iy)-P(iy)\right|\le |x|\,C e^{-\kappa y},\qquad \kappa>0.
$$

This difference tends to zero for every fixed $x$, including negative real parts. Lean uses the mean-value inequality on the segment. For each finite rational cusp, it reduces the fraction and uses Bézout's identity to build the determinant-one chart. These results give all of the endpoint limits in `VerticalCuspLimits` once a primitive is given. [Lean proof](Curve389A1CuspFormLimits.lean)

```mermaid
flowchart LR
    A["P(iy)<br/>One reference limit"] --- S["Horizontal segment at height y<br/>Difference bounded by |x| C exp(−κy)"]
    S --- B["P(x + iy)<br/>Same limit for every fixed x"]
```

## Two sign changes supply an upper bound

Write $q=e^{-2\pi t}$ and $Q(q)=f(q)/q$ for the weight-two newform's $q$-series quotient, extended to $Q(0)=1$. The script computes the first 96 coefficients from finite-field point counts and Hecke recurrences. A geometric majorant bounds the infinite tail using $|a_n|\le n^2$. On $0\le q\le 3/4$, rational intervals give $Q'(q)<-1$, $Q(19/50)>0$, and $Q(2/5)<0$. The fixed-point $q$ for the Fricke involution lies between $1/2$ and $3/4$. [Exact rational check](check_389a1_q_sign.py) · [Fixed-point bound in Lean](Curve389A1MellinBound.lean)

```mermaid
xychart-beta
    title "The normalized q-series quotient crosses zero once"
    x-axis "q" ["0", "0.125", "0.250", "0.375", "0.500", "0.625", "0.750"]
    y-axis "Q(q), rounded" -1.5 --> 1
    line [1.000, 0.722, 0.397, 0.032, -0.380, -0.852, -1.342]
    line [0, 0, 0, 0, 0, 0, 0]
```

The chart samples the 96-term sum. The rational proof covers every point in the interval and bounds the omitted terms. The unique zero lies between $0.38$ and $0.4$.

Under the positive Fricke relation $w(1/(389t))=389t^2w(t)$ for $w(t)=f(it)$, the single sign change above the Fricke fixed point reflects to one below it. If the two points are $a<b$, the polynomial $P(x)=(x-\log a)(x-\log b)$ has the same sign as the kernel in the three regions. Then $\int_0^\infty P(\log t)w(t)\,dt>0$. Each Mellin derivative inserts a factor of $\log t$, so this integral involves only derivatives of order at most two, and at least one is nonzero. This is a formalization route for the known sign-change method. [Moment proof](BSDMellinMoments.lean) · [Fricke reflection](BSDMellinSignChanges.lean) · [Delaunay, Theorem 1.1](https://www.numdam.org/item/10.5802/jtnb.480.pdf#page=4)

## Combining the checks

For an analytic completed function $F$ with $F(2-s)=F(s)$ near $1$, the order at $1$ is even. Once the formal period and the completed function are identified, the winding certificate supplies $F(1)=0$. The independent upper bound then forces order two. [Rank-two implication](Curve389A1ManinPeriods.lean)

Lean now constructs a primitive of the input cusp form, identifies its edge pairing, and derives the eigenvalue equation from matching coefficients of the actual curve. A matching cusp form provides an entire continuation of the curve's L-series and central vanishing. The formal existence of that matching cusp form and the use of the rational interval check to establish analytic rank two remain open in the project. [The proof from cusp values to the curve's L-series](EDGE-PERIODS.md)

### Reproduce the arithmetic

Run these commands from the repository root with Python 3.

```sh
python -B check_389a1_q_sign.py
python -B check_389a1_central_vanishing.py
python -B check_389a1_central_vanishing.py --lean-witness
```

The last command regenerates the 378 integer weights. The Lean certificate uses `decide +kernel` to verify their identity against independently generated relation rows.
