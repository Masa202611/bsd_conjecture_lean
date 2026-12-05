# From cusp values to periods on labeled edges

A cusp is an endpoint on the boundary of the upper half-plane. The period of an oriented edge is the primitive's value at its finish minus its value at its start. The conductor-389 certificate labels each edge using the bottom row of a determinant-one matrix. One period per label requires all edges carrying that label to have the same endpoint difference.

```mermaid
flowchart LR
    A["Two matrices have the same<br/>computed label modulo 389"] --> B["They differ by a left multiplier<br/>in the level-389 subgroup"]
    B --> C["The primitive changes<br/>by one constant in the upper half-plane"]
    T["Cusp charts preserve<br/>the identified endpoint limits"] --> E["Both endpoint values<br/>change by that constant"]
    C --> E
    E --> D["Subtract to recover<br/>the same edge period"]
```

If $A$ and $B$ have the same computed label, the lower-left entry of $BA^{-1}$ vanishes modulo $389$. This puts the left multiplier in $\Gamma_0(389)$. [Arithmetic proof](Curve389A1ProjectiveCosets.lean)

For a weight-two cusp form $f$ with primitive $P$, the derivative of $P(gz)$ is $f(z)$ when $g$ belongs to its determinant-one invariance group. Thus $P(gz)-P(z)=K_g$ is constant. When the original and transformed approaches converge to their endpoint values, both endpoints gain $K_g$, and the oriented difference is preserved. [Analytic proof](Curve389A1PeriodInvariance.lean) · [Weight-two differentials and modular symbols](https://wstein.org/books/modform/modform/weight_two.html#hecke-operators)

A determinant-one cusp chart pulls the differential back to the slash translate. Its primitive has one common limit at infinity. One vertical line in that chart becomes the canonical vertical approach to the represented cusp, which identifies the common limit. This lets the period comparison use the same potential on both columns of each labeled matrix. [Chart limits](Curve389A1ChartLimits.lean) · [Labeled periods](Curve389A1LabeledPeriods.lean)

Lean now constructs one period per label from the cusp form and its primitive. The winding certificate therefore applies without asking for a separate assignment of edge periods. With the level-389 weight-two Hecke equation of eigenvalue $-2$, it gives $P(\infty)=P(0)$ for the cusp limits. [Construction and winding certificate](Curve389A1LabeledPeriods.lean)

## Reading the central value on the imaginary axis

The cusp form is holomorphic, so Lean constructs a primitive on the upper half-plane. On the positive imaginary axis, the fundamental theorem of calculus gives the period between heights $a$ and $b$ from the integral of $i f(it)$. Absolute convergence and the endpoint limits give

$$
P(\infty)-P(0)=i\int_0^\infty f(it)\,dt=i\,\Lambda(f,1).
$$

Here $\Lambda$ includes Mathlib's Archimedean factor. At $s=1$ this factor is finite and nonzero.

```mermaid
flowchart LR
    F["Level-389 weight-two cusp form<br/>with T₂f = −2f"] --> Z["Winding certificate<br/>P(∞) − P(0) = 0"]
    Z --> M["Positive imaginary axis<br/>P(∞) − P(0) = i Λ(f, 1)"]
    M --> L["L(f, 1) = 0"]
```

The result applies to the modular form specified by the input equation. Applying it to the elliptic-curve L-function requires identifying the form and its coefficients with those of `389a1`. [Primitive](CuspFormPrimitive.lean) · [Central Mellin value](Curve389A1CentralMellin.lean)

For the completion including the conductor factor, Lean also obtains order exactly two if the function is even about $s=1$ and has order at most two. These two hypotheses remain to be verified for the curve in the same formalization. [Conditional rank theorem](Curve389A1CentralMellin.lean)

## Why the local factor at 2 enters the proof

For a Fourier expansion $f(z)=\sum_{n\ge0} a_n q^n$ with $q=e^{2\pi iz}$, the arguments $z/2$ and $(z+1)/2$ use opposite square roots of $q$. Their average cancels every odd power of the square root. The coefficient of $q^n$ in the average is $a_{2n}$. The term $2f(2z)$ contributes $2a_{n/2}$ when $n$ is even and zero otherwise.

```mermaid
flowchart LR
    A["Average f(z/2) and f((z+1)/2)"] --> B["Coefficient a(2n)"]
    C["Double the value f(2z)"] --> D["Add 2a(n/2) at even indices"]
    B --> E["Compare the sum with −2a(n)"]
    D --> E
```

The inverse of $1+2X+2X^2$ starts with $1-2X+2X^2+0X^3$. For example, at $n=2$ the two terms give $2+2\cdot1=4=-2\cdot(-2)$. For a multiplicative coefficient sequence, the same identity follows at every index by multiplying the identity on powers of two by the coefficient of the odd part. [Euler coefficients](Curve389A1TwoEuler.lean) · [Convergent expansions](Curve389A1HeckeExpansion.lean)

## Which local factor contributes to a prime power?

For a rational elliptic curve, the factor at a prime $p$ is supported on powers of $p$ and has constant coefficient 1. At coefficient index $2^j$, each odd-prime factor can only supply its coefficient at 1. The factor at 2 therefore supplies the entire coefficient at $2^j$. Lean proves this directly for the formal Euler product and also proves multiplicativity of the global coefficients. [Prime-power extraction](BSDRationalEuler.lean) · [Multiplicativity](BSDEllipticEuler.lean)

```mermaid
flowchart LR
    A["Read coefficient at 2ʲ"] --> B["Factor at 2 contributes its j-th coefficient"]
    A --> C["Each odd prime contributes 1 at index 1"]
    B --> D["The global coefficient equals the local coefficient at 2"]
    C --> D
```

For `389a1`, the explicit model has discriminant 389, so it is smooth modulo 2. Lean compares its reduction with the reduction of the minimal equation chosen in Mathlib. The comparison preserves the four affine points and the point at infinity. The residue field has size 2, so the trace is $2+1-5=-2$. This gives the local factor $(1+2X+2X^2)^{-1}$ for the actual curve and determines its formal Dirichlet coefficients at every $2^j$. [Smooth model comparison](BSDGoodReduction.lean) · [The curve's coefficients](Curve389A1ActualEuler.lean)

If a weight-two level-389 cusp form has all positive Fourier coefficients equal to the actual curve's Dirichlet coefficients, its analytic L-function supplies an entire continuation of the curve's series. Lean proves that this continuation vanishes at the center. The existence of the matching cusp form remains the modularity step. [Conditional continuation theorem](Curve389A1CurveCentral.lean)
