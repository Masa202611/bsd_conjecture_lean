# Birch and Swinnerton–Dyer research in Lean

**Can four sign changes distinguish order two from order four?** Both examples below balance at the center. Only one still balances when distance gets squared. [Explore the five-weight example and the conditional test for 501029.a1](ORDER-501029.md)

![Two symmetric patterns have the same signs but different second moments.](figures/five-masses.svg)

## Can 152 prime counts control 5,000 terms?

[From prime traces to an order bound](SERIES-ASSEMBLY.md) explains how Lean constructs the real series and both coefficient bounds from the same form. Lean verifies [the entire table of 152 prime traces](TRACE-TABLE.md). The exact-level witness and nine scores remain inputs. Exact order four also needs two vanishing identities.

## Three sample corrections and a real interval test

[Compare two curves on the same grid](GRID-APPROXIMATION.md). Lean constructs a fourth difference and proves an arbitrary-order boundary formula. [The lower bound](SCALE-DIFFERENCES.md) needs control at every positive tolerance. The numerical experiment reaches a finite tolerance. On the upper-bound side, nine real interval certificates suffice for the five sign conditions.

[How much precision do the signs require?](PRIME-ENVELOPES.md) A second certificate uses 152 prime counts. A separate model explains how a nearby pair of zeros can escape any fixed finite observation budget.

## A single crossing at level 389

**Can the missing terms change the sign?** Lean proves that a 64-term polynomial is already below −0.040 at the test point. With the stated series identities and growth bound, all later terms together can move it by at most 0.025. [How this leads to a conditional double zero for 389a1](AXIS-389A1.md)

![The polynomial has negative slope and the conditional error bound keeps the test value negative.](figures/axis-margin.svg)

## How many coefficients determine a form?

For two weight-two cusp forms at the same prime level p ≥ 7, Lean proves that agreement through coefficient ⌊(p−5)/6⌋ suffices. This uses the zero at the second cusp. [Proof](BSDPrimeDetermination.lean) · [Illustrated explanation](ETA-BRIDGE.md)

![The 64 coefficients at level 389 include one fixed by normalization, 18 prime indices and 45 composite indices.](figures/prime-grid.svg)

At level 389, normalization and the [Hecke relations](BSDPrimeHeckeTest.lean) reduce the comparison to the 18 blue circles. For example, the sixth coefficient is the product of the second and third. The comparison starts with two cusp forms. It cannot establish that a curve has a corresponding form.

> [!IMPORTANT]
> The general Birch and Swinnerton–Dyer conjecture remains open. [Clay Mathematics Institute](https://www.claymath.org/millennium/birch-and-swinnerton-dyer-conjecture/)

The [shared reduction](BSDThreeReduction.lean) isolates a single external lifting hypothesis. Given this hypothesis, Lean proves **rank equality for 11a1** and [**positive finite order at the center for the curve 389a1**](BSDCentralOrder.lean). The hypothesis remains unverified in this build. [Audit and remaining work](EXACT-LEVEL.md)

## Current status for 11a1

The curve is Cremona `11a1`, labeled `11.a2` in the LMFDB. [Curve data](https://www.lmfdb.org/EllipticCurve/Q/11/a/2)

$$
E\colon y^2+y=x^3-x^2-10x-20.
$$

| Question | Status |
| --- | --- |
| How many independent rational points are there? | **Lean proves algebraic rank zero.** Every rational point is twice another rational point, and the point group is finitely generated. [Theorem](ElevenA1Rank.lean) · [Proof guide](DESCENT-11A1.md) |
| Is the central value positive? | **Lean proves a positive lower bound for the eta product's Mellin transform at $s=1$.** Lean identifies every normalized weight-two cusp form at level 11 with the eta product. The curve still needs an exact-level modularity witness. [Analytic proof and decay graph](ANALYTIC-11A1.md) |
| What about general BSD? | Rank equality over the rational numbers, finiteness of the Tate–Shafarevich group, and the leading coefficient formula are research goals. [Progress log](PROGRESS.md) |

```mermaid
flowchart LR
    E["Elliptic curve 11a1"] --> D["2-descent: every rational point is a double"]
    D --> H["Height descent: finite generation"]
    H --> R["Algebraic rank zero<br/>Verified in Lean"]
    E --> Q["Eta product on the imaginary axis"]
    Q --> I["Mellin transform at 1 is positive<br/>Verified in Lean"]
    I --> L["Conditional rank equality"]
    R --> L
    M["Open · exact-level witness for 11a1"] -.-> L
```

### Count points over finite fields

At a prime of good reduction, the local trace is $a_p=p+1-\#E(\mathbb F_p)$. The bars show the difference from $p+1$ for four primes. [Point counts and local polynomials in Lean](ElevenA1Local.lean)

```mermaid
xychart-beta
    title "Local traces for 11a1"
    x-axis "Good prime p" [2, 3, 5, 7]
    y-axis "Local trace a_p" -3 --> 2
    bar [-2, -1, 1, -2]
```

| Prime $p$ | 2 | 3 | 5 | 7 |
| --- | ---: | ---: | ---: | ---: |
| $\#E(\mathbb F_p)$ | 5 | 5 | 5 | 10 |
| $a_p$ | −2 | −1 | 1 | −2 |

## Rank two at conductor 389

**New conditional result.** With exact-level modularity, the curve’s own L-series extends to Re(s) > 0 and vanishes at 1 to positive finite order. [Why one unknown coefficient does not block this argument](SPLIT-CENTRAL.md). The exact order two remains a target.

![Indices grouped into columns by powers of 389. Only the top row needs to match before applying the Euler factor correction.](figures/split-factor.svg)

For `389a1`, the [period certificate](ANALYTIC-389A1.md) uses 378 Manin and Hecke rows. Under the exact-level hypothesis the [local correction](SPLIT-CENTRAL.md) preserves all zero multiplicities on the open right half-plane. Lean proves that the [additional series input](Curve389A1SeriesTest.lean) would force exact order two. Both the modularity witness and that series input remain to be constructed. [Period and Euler-factor diagrams](EDGE-PERIODS.md)

## Local divisibility and saturation

Lean proves that restriction with a trace reflects divisibility by $n$ when the trace degree is coprime to $n$. A separate theorem shows how a family of local tests can certify saturation of a subgroup of an abelian group. At the good prime 19 of `389a1`, the two points $(0,0)$ and $(1,0)$ have the same triple after reduction, so the test modulo five detects the sum of their coefficients. Its kernel in the coefficient lattice has index five. [General theorems and an illustrated example](LOCAL-TORSION.md)

### More finite tests

- [Three finite certificates](FINITE-CERTIFICATES.md) cover eta coefficients, complementary local reductions, and a bound on Mellin vanishing.
- [What observations can distinguish](OBSERVATION-LIMITS.md) explains the accuracy needed for recovery and shows when a second test adds information.
- [From prime coefficients to every good trace](BSDTraceDetermination.lean) requires an independent modularity witness.

## Build and verify

The project pins Lean `v4.37.0-rc1` and the exact public Mathlib fork revision used for the local checks.

```sh
lake update
lake exe cache get
lake build
lake env lean Verify.lean
```

[Verify.lean](Verify.lean) prints the axiom dependencies of the principal theorems. The audited results use at most `propext`, `Classical.choice`, and `Quot.sound`. The integer winding certificate has no axiom dependencies.

- [Verification log and milestones](PROGRESS.md)
- [Research notes, related work, and controlled experiments](RESEARCH.md)
- [Higher-rank literature and reproducible arithmetic checks](FRONTIER-2026-12-05.md)
- [Citation](CITATION.cff) and [Apache 2.0 license](LICENSE)

Codex assisted with Lean implementation, verification, and documentation.
