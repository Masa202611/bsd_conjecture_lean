# Why the central L-value of 11a1 is positive

The classical eta product for the level-11 newform gives the exact bound $L(E,1)\ge(\pi/8)e^{-4\pi}>0$ for `11a1`. The analytic argument below uses the known newform identification. Lean independently proves algebraic rank zero by 2-descent. [Curve data](https://www.lmfdb.org/EllipticCurve/Q/11/a/2) · [Algebraic rank in Lean](ElevenA1Rank.lean)

## 1. Evaluate the newform on the imaginary axis

Martin and Ono give $f(z)=\eta(z)^2\eta(11z)^2$ for the normalized cusp form of weight 2 and level 11. It corresponds to the curve `11a1`, with $L(E,s)=L(f,s)$. [Martin–Ono, Theorem 1](https://uva.theopenscholar.com/files/ken-ono/files/026_8.pdf#page=2) · [Newform 11.2.a.a and the curve class 11.a](https://www.lmfdb.org/ModularForm/GL2/Q/holomorphic/11/2/a/a/)

Write $q=e^{-2\pi t}$ for $t>0$ and $P(q)=\prod_{n\ge1}(1-q^n)$. The leading factors multiply to $q^{2/24}q^{22/24}=q$, so

$$
f(it)=qP(q)^2P(q^{11})^2.
$$

Every factor is in $(0,1]$. A bound on the tails keeps the infinite product positive. Both products are at most $1$, so the leading factor $q$ gives the upper bound. [Positive real product in Lean](ElevenA1QProduct.lean) · [Identification with Mathlib’s infinite product](ElevenA1TProd.lean)

### The product stays below a decaying envelope

```mermaid
xychart-beta
    title "Eta product and its exponential envelope"
    x-axis "t on the imaginary axis" ["0.25", "0.50", "0.75", "1.00", "1.25", "1.50", "1.75", "2.00"]
    y-axis "log10 of the value" -6 --> 0
    line [-0.933, -1.404, -2.054, -2.730, -3.411, -4.093, -4.775, -5.458]
    line [-0.682, -1.364, -2.047, -2.729, -3.411, -4.093, -4.775, -5.458]
```

The lower line is the eta product, sampled with 200 factors in each product. The upper line is $e^{-2\pi t}$. Each vertical unit is a factor of ten. The illustration rounds sampled values to three decimals. The Lean inequalities hold pointwise, including between samples. [Complex product in Lean](ElevenA1EtaEuler.lean)

## 2. A small interval gives a positive contribution

For $1\le t\le2$, the inequality $e^{2\pi t}\ge1+2\pi t\ge3$ gives $q\le1/3$, and $q^{11}\le q$. The finite-product estimate yields $P(u)\ge1/2$ for $0\le u\le1/3$. Thus

$$
f(it)\ge\frac{q}{16}\ge\frac{e^{-4\pi}}{16}>0\qquad(1\le t\le2).
$$

The interval has length $1$, so its lower bound also bounds the contribution to the integral. The rest of the positive axis contributes a nonnegative amount. Lean first proves the product identity with frequency $b>0$ and uses $b\ge2$ for the interval bound. The classical frequency is $b=2\pi$. [Product and interval estimate in Lean](ElevenA1EtaEuler.lean) · [Integral estimate in Lean](ElevenA1MellinBound.lean)

```mermaid
flowchart LR
    Q["Each product factor is at most 1"] --> U["Upper bound controls the whole integral"]
    B["Product has a positive lower bound on [1, 2]"] --> P["A unit interval contributes positive area"]
    U --> I["The integral is finite and positive"]
    P --> I
    I -.-> L["Match the integral to the curve's L-value"]
```

## 3. Connect the integral to the central value

The Mellin transform of the cusp form gives

$$
(2\pi)^{-s}\Gamma(s)L(f,s)
  =\int_0^\infty f(it)t^{s-1}\,dt.
$$

The cusp conditions ensure convergence at both ends and give the analytic continuation used in the classical argument. At $s=1$, $\Gamma(1)=1$. Consequently,

$$
L(E,1)=2\pi\int_0^\infty f(it)\,dt
       \ge\frac{\pi}{8}e^{-4\pi}>0.
$$

This yields analytic rank zero in the classical argument. [Mathlib’s cusp-form Mellin transform](https://leanprover-community.github.io/mathlib4_docs/Mathlib/NumberTheory/ModularForms/LFunction.html) · [Gamma-factor normalization](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Analysis/SpecialFunctions/Gamma/Deligne.html)

## Formalization boundary

Lean verifies integrability for every $b>0$ by comparing the measurable product with $e^{-bt}$. For $b\ge2$, it proves the lower bound without an integrability hypothesis. Lean identifies the product with Mathlib's `ModularForm.eta` at $b=2\pi$. It computes the Mellin transform of the actual eta product at $s=1$ as the real integral embedded in $\mathbb C$, and proves its real part is at least $e^{-4\pi}/16$. [Real integral](ElevenA1MellinBound.lean) [Dedekind eta and Mellin proof](ElevenA1EtaMellin.lean)

The remaining formal work is to construct the normalized level-11 cusp form from this eta product, apply the cusp-width-one normalization, and identify its L-function with that of the curve. The classical eta-quotient criterion gives concrete checks for the first step. The two exponent sums are $2+22=24$ and $22+2=24$, the character is trivial because $11^2$ is a square, and the cusp-order calculation gives order $1$ at each of the two cusps. Lean now checks the passage from the Mellin value to the uncompleted cusp-form L-value and the identity of entire continuations when all the Dirichlet coefficients match at cusp width one. Constructing the level-11 cusp form and proving that coefficient match are the remaining inputs. [Cusp-form L-value and comparison](ElevenA1CuspL.lean) [Eta-quotient criteria](https://msp.org/involve/2020/13-5/involve-v13-n5-p12-s.pdf#page=4) [Mathlib's Mellin identity](https://leanprover-community.github.io/mathlib4_docs/Mathlib/NumberTheory/ModularForms/LFunction.html#CuspForm.Λ_eq_mellin)
