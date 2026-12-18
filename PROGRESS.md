# BSD milestones and verification log

This project tracks formal work toward the Birch and Swinnerton-Dyer conjecture for elliptic curves over the rational numbers. The rank statement compares the order of vanishing of $L(E,s)$ at $s=1$ with the number of independent directions in $E(\mathbb Q)$. [Official problem statement](https://www.claymath.org/library/monographs/MPPc.pdf#page=48)

```mermaid
flowchart TD
    A["Verified in Lean<br/>11a1 point counts and local factors"]
    G["Verified in Lean<br/>Positive eta-product Mellin value at 1"]
    J["Verified in Lean<br/>11a1 algebraic rank zero"]
    B["Rank equality for 11a1<br/>Supply the exact-level modularity witness"]
    C["Known rank-zero and rank-one theorems"]
    D["Research direction<br/>New rank-two and higher families"]
    E["General rank equality over the rationals"]
    F["Refined BSD<br/>Leading coefficient and finiteness of Sha"]
    A --> G
    A --> J
    G --> B
    J --> B
    B -.-> C
    B -.-> D
    C -.-> E
    D -.-> E
    E -.-> F
    classDef done fill:#e2f3e8,color:#143c29,stroke:#408760
    class A,G,J done
```

Solid arrows show the order of work on `11a1`. The dotted arrows show research directions that require separate arguments.

## 2026-12-18 · All 152 prime traces verified

[Digit extraction](TRACE-TABLE.md) counts equal keys in two finite sets and applies to the model for 501029.a1. The kernel verifies coverage, each row and the link to the geometric trace. The new order reduction takes the exact-level witness and the nine scores. The aggregate audit covers 351 declarations. An independent enumerator checks 35,075,443 pairs.

## 2026-12-18 · Uncertain coefficients and finite resolution

**2026-12-18.** [The prime cap reduction](SERIES-ASSEMBLY.md) combines integrality including the level prime, termwise differentiation, the imaginary-axis expansion and a largest-prime-factor split. Lean derives the two list comparisons from the prime traces. Python independently reconstructs all 5,000 pairs at caps 71, 877 and 881. Only the last passes all nine tests. The aggregate audit now covers 346 declarations.

[Two signed lists](BSDHornerEnvelope.lean) control values and slopes of a single polynomial. The [two-ordinate bound](BSDTraceEnvelope.lean) includes characteristic two. The [numerical comparison](PRIME-ENVELOPES.md) uses 152 primes and independent packed point counts. A separate [model theorem](BSDPhaseResolution.lean) distinguishes a finite observation limit from a threshold crossed infinitely often. Concrete score inputs and the analytic identification of that model remain outside the formal results.

## 2026-12-14 · Corrected grids and nine real windows

[From log moments to scale differences](SCALE-DIFFERENCES.md) gives a conditional lower bound for arbitrary order. [Finite grids](GRID-APPROXIMATION.md) provide explicit primitives, a control at level 389 and a finite error budget at level 501029. Lean checks the construction and the implication from nine signed windows to the five margins. The compressed Python test uses 154 prime traces and 2,100 Horner updates, with a separate full-prefix audit. The concrete certificates, modular identifications and all-tolerances estimate remain open in Lean.

## 2026-12-13 · Two crossings and the missing second derivative

[The general reflection bound](BSDFrickeFiniteSigns.lean) pairs any finite set of cuts. [Five weights](BSDFiveMasses.lean) show why even symmetry and four sign changes can leave an order-two zero. For 501029.a1, [the series reduction](Curve501029A1Series.lean) includes a proved coefficient bound and a uniform 0.001 tail budget. The Python checker covers twelve subintervals. The [same-form construction](Curve501029A1Assembly.lean) now supplies the series identities under the exact-level hypothesis. The concrete finite inequalities remain open in Lean. [Graph, exact statements and remaining work](ORDER-501029.md)

## 2026-12-13 · From a prime-level sign to a double-zero test

The [prime-level functional equation](BSDPrimeFunctionalEquation.lean) leads to a [parity test](BSDPrimeParity.lean) at every finite central order. The split correction [preserves multiplicities](BSDSplitOrder.lean) on the open right half-plane. For 389a1 the fixed point supplies the positive sign under the series conditions. A [64-term polynomial](Curve389A1Polynomial.lean) and a [tail estimate](BSDTail64.lean) give a [conditional order-two theorem](Curve389A1SeriesTest.lean). The exact-level witness and the identification and growth of the series remain open in this build. [Illustrated explanation](AXIS-389A1.md)

## 2026-12-12 · Central vanishing for the curve

The [good-prime comparison](BSDIntegralEuler.lean) applies to any integral equation away from its discriminant. For 389a1 the [bad Euler polynomial](Curve389A1BadEuler.lean) is 1 − X. These results transfer central vanishing from the form to the curve under the same exact-level hypothesis. The [order is positive and finite](BSDCentralOrder.lean). The proof covers the open right half-plane and leaves the exact order open. [Diagram and proof guide](SPLIT-CENTRAL.md)

## 2026-12-12 · Two cusps and finite determination

- [Prime levels](BSDPrimeDetermination.lean). Invariance, holomorphy and two cusp estimates give a finite equality test for weight-two cusp forms. At 389 it uses 64 coefficients, or [18 primes under the Hecke conditions](BSDPrimeHeckeTest.lean). These bounds suffice without a claim of optimality.
- [11a1](ETA-BRIDGE.md). Both cusp bounds and all eta coefficients are now derived for a normalized form. The [rank theorem](ElevenA1ArithmeticInput.lean) assumes exact-level arithmetic data.
- [389a1](Curve389A1ExactCentral.lean). The exact-level input gives a form with vanishing central value. The [paired local reductions](Curve389A1PairedReduction.lean) test complementary directions modulo five.
- [Shared input](EXACT-LEVEL.md). Both models pass a projective test modulo two. The conditional lift uses the branch at three. The external proof has not been checked end to end here.
- [Observation limits](OBSERVATION-LIMITS.md) and [finite sign tests](FINITE-CERTIFICATES.md) give separate criteria for recovery and analytic upper bounds.

| Checkpoint | Evidence required | Status and significance |
| --- | --- | --- |
| **1. Local computations** | Verify good reduction at $2,3,5,7$, count points and compute local polynomials. | **Verified in Lean.** Reproduces known arithmetic for `11a1`. [Local computations](ElevenA1Local.lean) |
| **2. Rank equality for one curve** | Verify algebraic rank zero and $L(E,1)\ne0$ for the same curve. | **Algebraic rank zero verified in Lean.** The classical analytic argument is written out, and Lean verifies the positive eta-product Mellin value at $s=1$. The identification with the curve's L-value remains open in Lean. [Rank theorem](ElevenA1Rank.lean) · [Analytic proof](ANALYTIC-11A1.md) |
| **3. Known analytic rank-zero and rank-one cases** | Formally derive equality of ranks, with traceable analytic continuation and rank definitions, for the full scope of the known results. | A substantial formalization of established mathematics. [Official problem statement](https://www.claymath.org/library/monographs/MPPc.pdf#page=49) |
| **4. New higher-rank cases** | State a precise family and verify a new link between independent global points or rank bounds and the corresponding higher-order L-function vanishing. Check priority against the literature. | Research direction. [Example of higher-rank research](https://www.jstage.jst.go.jp/article/jmath/76/3/76_855/_article/-char/en) |
| **5. General rank equality** | Join the analytic continuation and the finite algebraic rank of every elliptic curve over $\mathbb Q$, with the conjecture visible as the conclusion. | Open. [Clay Mathematics Institute status](https://www.claymath.org/millennium/birch-and-swinnerton-dyer-conjecture/) · [Existing Lean statement](https://github.com/lean-dojo/LeanMillenniumPrizeProblems/blob/main/Problems/BirchSwinnertonDyer/Millennium.lean) |
| **6. Refined BSD** | Prove finiteness of $\mathrm{Sha}$ and the leading coefficient formula, using the period, regulator, Tamagawa numbers and torsion from the same curve and normalization. | Open in general. [Official problem statement](https://www.claymath.org/library/monographs/MPPc.pdf#page=48) · [Partial results on the leading coefficient](https://arxiv.org/abs/1512.06894) |

## Verification log

### 2026-12-06 · Publish the cusp-period and Euler-factor proofs

- Lean constructs a holomorphic primitive and uses determinant-one cusp charts to show that edges with the same projective label have the same boundary period. The winding certificate then connects to the central Mellin integral. [Proof and diagrams](EDGE-PERIODS.md)
- Lean proves multiplicativity of the formal elliptic-curve Dirichlet coefficients over any number field and extracts the local factor at each rational prime power. At 2, a comparison with the minimal equation makes the `389a1` factor explicit. Given a matching weight-two cusp form of level 389, Lean constructs an entire continuation of the actual curve series with central value zero. [Multiplicativity](BSDEllipticEuler.lean) · [Conditional continuation theorem](Curve389A1CurveCentral.lean)
- The independent Python checks reproduce eleven finite-field reduction kernels and check the Gaussian moment and integral precision examples. The arithmetic checks concern reductions of the two specified points. [Literature and checks](FRONTIER-2026-12-05.md)

### 2026-12-06 · General local divisibility and the first curve certificate

- Lean proves the finite-group divisibility test, coprime trace descent, and a saturation criterion for a family of local observations. An integer example demonstrates why the coprime trace hypothesis matters. [General Lean theorems](BSDLocalDivisibility.lean)
- On `389a1`, the test at 19 gives the exact equation $u+v=0\pmod{5}$ on the coefficients of two specified points. It supplies one local condition for the saturation criterion. Constructing the complete detecting family and relating the arithmetic maps to integral Selmer complexes remain open in this project. [Point count](Curve389A1Prime19.lean) · [Formal reduction](Curve389A1Reduction19.lean) · [Proof guide](LOCAL-TORSION.md)
- The degree-five group ring has an integral compatibility condition between its two character components. A separate pair of matrices shows how the first-order terms can differ while the determinants and augmentations agree. [Character compatibility](BSDCyclicFive.lean) · [First-order example](BSDLocalTorsionControl.lean)

### 2026-12-01 · Local computations and the first descent certificates

- **Literature and control experiment.** A rank-zero twist and a rank-two twist share their first five prime factors and their functional equation sign. The finite-field point counts agree under direct enumeration and a separate quadratic-character sum. [Data, controls and sources](RESEARCH.md)
- **Local arithmetic.** The model of `11a1` has discriminant $-11^5$ and point at infinity $(0:1:0)$. The point counts at $2,3,5,7$ are $5,5,5,10$. Lean checks the local polynomials and the distinct tangents at the singular point modulo $11$. [Local arithmetic](ElevenA1Local.lean)
- **Positive infinite products.** For $0\le q<1$, a geometric tail estimate gives $(1-q)\prod_{j=1}^N(1-q^{k+j})\ge 1-q-q^{k+1}$. Choose $q^{k+1}\le(1-q)/2$ to keep a positive common lower bound. For $q=1/2$, $k=1$ gives $1/4$. The proof also checks positivity for $q=99/100$. The identification with Mathlib's unconditional infinite product uses finite subsets, and the product is transported under a continuous ring homomorphism. Audits covered five product declarations and seven declarations across the infinite-product and initial descent modules. [Real products](ElevenA1QProduct.lean) · [Mathlib infinite product](ElevenA1TProd.lean)
- **Cubic descent field.** The classical argument uses class number one and a unit obstruction at $2$. Lean checks the root correspondence, discriminant $-44$, and the nonsquare residue of $1-X$ modulo $X^3$. The cubic $T^3-2T^2+2$ is irreducible at $2$ by Eisenstein's criterion. Clearing denominators in a purported rational root yields $a^3-2a^2b+2b^3=0$, which forces both $a$ and $b$ even. The corresponding completed-square coordinate satisfies $y+1/2\ne0$ at an affine rational point. [Early descent](ElevenA1Descent.lean) · [Cubic polynomial](ElevenA1DescentPolynomial.lean)
- **Norm calculation.** Lean computes the determinant formula $N(x-\alpha)=x^3-x^2-10x-79/4$ and $(1-\theta)^{-1}=\theta^2-\theta-1$. It checks the reductions $\theta=3,5$ modulo $11$, giving $\alpha=2,5$, and the squared norms $121/4$ and $14641/4$ at $(5,5)$ and $(16,60)$. The polynomial, field and norm modules have 15 audited declarations. [Field](ElevenA1DescentField.lean) · [Norm](ElevenA1DescentNorm.lean)

### 2026-12-02 · The descent injection, integer ring and class number

- **Descent injection.** Chord relations give the homomorphism to $K^\times/K^{\times2}$. Norm-polynomial and halving identities show that its kernel is exactly $2E(\mathbb Q)$. The reusable construction takes a nonrational $\alpha$ and the matching norm of a completed cubic. The audit covered 23 declarations across nine modules. [Homomorphism](RationalTwoDescentHom.lean) · [Kernel](RationalTwoDescentKernel.lean) · [Norm certificate](TwoDescentNormCertificate.lean) · [11a1 injection](ElevenA1DescentInjective.lean)
- **Integer ring.** Trace denominators divide $22$. Local checks at $2$ and $11$ remove both potential index primes. The residue calculation at $11$ uses the vector $(4,3,1)$. [Integer ring](ElevenA1IntegerRing.lean)
- **Class number one.** A certificate covers the fundamental cube with $4096$ boxes and bounds the absolute norm of an approximation error by $4095/4096$. Lean deduces principality of ideals. Seven modules contributed 17 audited declarations. [Certificate generator](check_order_norm_cover.py) · [Soundness](ElevenA1NormCoverSound.lean) · [Norm approximation](ElevenA1NormApproximation.lean) · [Principal ideals](ElevenA1PrincipalIdeals.lean)

### 2026-12-03 · Local arithmetic reduces the descent class to a unit

Write $x=A/d^2$ and $y=B/d^3$ with $\gcd(A,d)=1$. The integral element $\gamma=2d^2(x-\alpha)$ has norm $2(2B+d^3)^2$. At each rational prime, at most one prime ideal above it divides $\gamma$, and any such prime ideal has residue degree one. Thus the norm recovers the ideal multiplicity. The example $(5,5)$ gives norm $242$ and residue root $\theta=5$ in characteristic $11$, with $2x\bmod 11=10$. The checks include negative rational coordinates and a case with denominator $30$. Seven modules contributed 22 audited declarations. [Denominators](ElevenA1RationalDenominators.lean) · [Integral numerator](ElevenA1DescentNumerator.lean) · [Prime support](ElevenA1PrimeIdealSupport.lean) · [Ideal norm](ElevenA1PrimeFactorNorm.lean)

All multiplicities away from $2$ are even, and $(2)=(\theta)^3$. Multiplying by $\theta$ makes the multiplicity at the prime above $2$ even as well. The reusable factor-parity lemma then writes $\theta\gamma=u w^2$. Rescaling and taking norms gives $x-\alpha$ as a square times a norm-one unit. Four modules contributed 13 audited declarations at this step. [Parity](ElevenA1FactorParity.lean) · [Ramification at two](ElevenA1RamificationAtTwo.lean) · [Generic square criterion](FactorParitySquare.lean) · [Norm-one unit](ElevenA1SquareNumerator.lean)

### 2026-12-03 · Unit reduction and algebraic rank zero

- **A small residue ring detects the unit class.** Multiplying $x-\alpha$ by $d^2$ for even $d$ or by $(\theta d)^2$ for odd $d$ gives an integral element congruent to $1$ modulo $\theta^2$. Squares have residue $0$ or $1$, and $1-\theta$ has nonsquare residue. The descent unit has residue $1$. If the norm-one unit group is cyclic, these facts force the unit into the trivial square class. The residue and real-root modules contributed 11 audited declarations. [Unit reduction](ElevenA1UnitReduction.lean) · [Denominator cases](DESCENT-11A1.md)
- **Cyclicity removes the last descent hypothesis.** For $t\ge0$, the cubic is $(t-4/3)^2(t+2/3)+22/27>0$, and it is strictly increasing on the negative axis. This gives signature $(1,1)$. Dirichlet's unit theorem gives one free generator. Dividing a unit by its norm sign maps onto the norm-one units, so that group is cyclic too. The Lean theorem that every rational point is a double follows. [Real root](ElevenA1RealRoot.lean) · [Unit group](ElevenA1UnitGroup.lean) · [Dirichlet's unit theorem](https://leanprover-community.github.io/mathlib4_docs/Mathlib/NumberTheory/NumberField/Units/DirichletTheorem.html)
- **Height descent gives finite generation and rank zero.** The approximate parallelogram law and Northcott's property give finite generation. Doubling descends to a surjection on the torsion-free quotient. Any free coordinate would then require an integer whose double is $1$, so the algebraic rank is zero. A separate Lean file imports and checks doubling surjectivity, finite generation and rank zero. The unit group and rank modules have four audited declarations. The height-based proof uses the pinned Mathlib dependencies directly. [Rank proof](ElevenA1Rank.lean) · [Public import check](Verify.lean) · [Mathlib height estimate](https://leanprover-community.github.io/mathlib4_docs/Mathlib/NumberTheory/Height/EllipticCurve.html#WeierstrassCurve.Affine.approx_parallelogram_law) · [Related Mordell–Weil formalization](https://github.com/MichaelStollBayreuth/EllipticCurves/blob/main/EllipticCurves/MordellWeil.lean)

### 2026-12-03 · Analytic interval estimate and a refined-BSD lemma

On the imaginary axis the complex exponential product is the real expression $qP(q)^2P(q^{11})^2$ embedded in $\mathbb C$, with $q=e^{-bt}$. For $b\ge2$ and $1\le t\le2$, the real part is at least $e^{-2b}/16$. The interval has length one, and the expression is nonnegative elsewhere. This gave the original integral estimate under an integrability hypothesis. [Product and interval estimate](ElevenA1EtaEuler.lean) · [Integral estimate](ElevenA1MellinBound.lean)

Two positive rational numbers with identical $p$-adic valuations at every prime are equal. Lean proves this by comparing the prime factorizations of the numerator and denominator of their quotient. The lemma is reusable after establishing rationality, positivity and equality at all primes for the two normalized quantities

$$
A=\frac{L^{(r)}(E,1)}{r!\,\Omega_E\,\operatorname{Reg}(E)},\qquad
B=\frac{|\mathrm{Sha}(E/\mathbb Q)|\prod_{p<\infty}c_p}
{|E(\mathbb Q)_{\mathrm{tors}}|^2}.
$$

Here $r$ must be established and $\mathrm{Sha}$ must be finite. Six audited declarations cover the eta-expression and rational-valuation modules. [Valuation lemma](RefinedBSDValuations.lean)

### 2026-12-04 · A finite, positive integral for the 11a1 eta product

Lean proves measurability by taking the limit of finite products. Both infinite-product factors are at most one, so the real integrand is bounded above by $e^{-bt}$ and integrable on $(0,\infty)$ for every $b>0$. Combining this with the interval estimate yields

$$
\int_0^\infty qP(q)^2P(q^{11})^2\,dt \ge \frac{e^{-2b}}{16}
\quad\text{for } q=e^{-bt},\ b\ge2.
$$

The lower bound has no integrability hypothesis. Four audited declarations in the real-integral module use only `propext`, `Classical.choice` and `Quot.sound`. [Lean proof](ElevenA1MellinBound.lean) · [Graph and derivation](ANALYTIC-11A1.md)

At $b=2\pi$, Lean identifies the exponential product with Mathlib's Dedekind eta product $\eta(z)^2\eta(11z)^2$. At $s=1$, its complex Mellin transform is the embedded real integral, and its real part is at least $e^{-4\pi}/16$. Three audited declarations in this module use the same standard axioms. The curve's L-value still requires the level-11 cusp form and the curve-to-newform identification. [Dedekind eta and Mellin proof](ElevenA1EtaMellin.lean) [Remaining proof steps](ANALYTIC-11A1.md#formalization-boundary)

### 2026-12-05 · Rank-two checkpoint at conductor 389

Lean verifies five points over $\mathbb F_2$ and trace $-2$ for `389a1`. The Lean kernel regenerates the relation rows and proves that an integer combination of 378 of them is exactly $290$ times the central symbol. A rational interval calculation bounds the full $q$-series quotient and gives a unique sign change on the upper half of the imaginary axis. Lean derives both Manin relations by reversing an edge or telescoping around a triangle. The central period, even reflection, and order-at-most-two implication are connected through explicitly stated Lean hypotheses. [Manin period proof](Curve389A1ManinPeriods.lean) The link from the actual newform to these hypotheses and to the elliptic curve's L-function remains open in Lean. [Case study and checks](ANALYTIC-389A1.md)

The reusable analytic statements cover local normalization by a nonzero factor, root-number parity, and analytic-order bounds from logarithmic moments. The bounds concern analytic order. Applying them to families still requires input that links the analytic and arithmetic ranks. [Normalization and parity](BSDAnalyticNormalization.lean) [Mellin moments](BSDMellinMoments.lean)

### 2026-12-05 · Vertical cusp limits give the central period relation

Lean derives both representative independence and the Hecke row identities from limits of a primitive $P$. The chain rule makes $2P(z)+P(2z)+P(z/2)+P((z+1)/2)$ constant for an eigenfunction with $T_2 f=-2f$. Taking vertical limits and subtracting the sums at the ends of an edge gives its Hecke row identity. The winding certificate then gives equal potentials at $0$ and $\infty$. This implication still assumes the analytic Hecke equation, the existence of the specified limits, and compatible edge periods for the primitive. [Lean proof](Curve389A1CuspLimits.lean) · [Diagram and derivation](ANALYTIC-389A1.md#how-a-hecke-equation-controls-the-endpoint-values)

### 2026-12-05 · Convergence of the primitive at a finite cusp

Lean verifies the determinant-one coordinate change $\gamma(-d/c+iy)=a/c+i/(c^2y)$ and differentiates a primitive along this ray. Absolute integrability of the transformed derivative gives the finite cusp value as the value at height one plus an improper integral. A continuous integrand with an exponential bound is absolutely integrable on this ray. [Lean proofs](Curve389A1CuspIntegral.lean) · [Coordinate diagram](ANALYTIC-389A1.md#obtaining-a-finite-cusp-limit-from-a-convergent-integral)

For a weight-two cusp form of an arithmetic subgroup, the derivative along the chart is $i$ times its slash translate. The exponential estimate for the translate now supplies the integrability hypothesis, including for the chart at zero. The theorem assumes a primitive and proves existence of its finite endpoint value. [Cusp-form limit](Curve389A1CuspFormLimits.lean)

### 2026-12-05 · One limit at infinity and all rational cusp values

An absolutely convergent integral supplies the limit on the imaginary axis. A horizontal comparison bounds the difference from any fixed vertical line at height $y$ by $|x|Ce^{-\kappa y}$. Reducing each finite rational cusp and completing its coordinates with Bézout's identity supplies a determinant-one chart there. Lean now constructs `VerticalCuspLimits` from a primitive of a weight-two cusp form of an arithmetic group. [Lean construction](Curve389A1CuspFormLimits.lean) · [Horizontal comparison](ANALYTIC-389A1.md#why-vertical-lines-share-a-limit-at-infinity)

## The classical rank-zero argument for 11a1

- **Analytic.** The level-11 newform is $f(z)=\eta(z)^2\eta(11z)^2$. At $s=1$, the Mellin formula and the curve–newform identification give $L(E,1)=2\pi\int_0^\infty f(it)\,dt>0$. The formal connection from the product to the curve's L-function remains a milestone. [Visual derivation](ANALYTIC-11A1.md) · [Martin–Ono, Theorem 1](https://uva.theopenscholar.com/files/ken-ono/files/026_8.pdf#page=2) · [LMFDB newform](https://www.lmfdb.org/ModularForm/GL2/Q/holomorphic/11/2/a/a/)
- **Algebraic.** The direct 2-descent described above is formalized. Fisher's result on the rank over the 5-division field gives a separate check against the literature. [Descent explanation](DESCENT-11A1.md) · [Fisher](https://doi.org/10.1112/S0024611502013977)

## Proof obligations for general BSD

- **Connect analysis and arithmetic at higher rank.** Burns, Kurihara and Sano's Theorem 1.14 gives a route to the $p$-part of the classical formula across reduction types. Its hypotheses include rank equality, finiteness of $\mathrm{Sha}$, the Iwasawa main conjecture, a generalized Perrin–Riou conjecture and nonvanishing of a Bockstein regulator. This route uses the rank equality and finiteness as inputs. [Theorem 1.14](https://kurihara.math.keio.ac.jp/bks4.pdf#page=8)
- **Define the invariants of the same curve.** LeanDojo's `ClayBirchSwinnertonDyer` states rank equality in terms of finite rank and the first nonzero Taylor coefficient. The refined statement in the same file has a caveat about freely chosen parameters. A faithful formulation needs the Tate–Shafarevich group as the kernel of the global-to-local cohomology map and the actual period, regulator, Tamagawa numbers and torsion order. [LeanDojo rank statement](https://github.com/lean-dojo/LeanMillenniumPrizeProblems/blob/main/Problems/BirchSwinnertonDyer/Millennium.lean#L872) · [Refined statement caveat](https://github.com/lean-dojo/LeanMillenniumPrizeProblems/blob/main/Problems/BirchSwinnertonDyer/Millennium.lean#L1514) · [Wiles's problem statement](https://www.claymath.org/library/monographs/MPPc.pdf#page=48)

## Criteria for reporting a result

Record the object, hypotheses, closest known result and a reproducible artifact for each claim. Read the Lean statement against the mathematical claim and use `#print axioms` to audit its dependencies. Figures label the parts checked in Lean and the identifications that remain open. [Lean proof validation](https://lean-lang.org/doc/reference/latest/ValidatingProofs/)
