# Birch and Swinnerton–Dyer research in Lean

**Lean 4 verifies algebraic rank zero for the elliptic curve `11a1`. For the known rank-two curve `389a1`, Lean checks the integer certificate for its central modular symbol.**

> [!IMPORTANT]
> The general Birch and Swinnerton–Dyer conjecture remains open. [Clay Mathematics Institute](https://www.claymath.org/millennium/birch-and-swinnerton-dyer-conjecture/)

## Current status

The curve is Cremona `11a1`, labeled `11.a2` in the LMFDB. [Curve data](https://www.lmfdb.org/EllipticCurve/Q/11/a/2)

$$
E\colon y^2+y=x^3-x^2-10x-20.
$$

| Question | Status |
| --- | --- |
| How many independent rational points are there? | **Lean proves algebraic rank zero.** Every rational point is twice another rational point, and the point group is finitely generated. [Theorem](ElevenA1Rank.lean) · [Proof guide](DESCENT-11A1.md) |
| Is the central value positive? | **Lean proves a positive lower bound for the eta product's Mellin transform at $s=1$.** The formal identification with the newform and the curve’s L-function is open. [Analytic proof and decay graph](ANALYTIC-11A1.md) |
| What about general BSD? | Rank equality over the rational numbers, finiteness of the Tate–Shafarevich group, and the leading coefficient formula are research goals. [Progress log](PROGRESS.md) |

```mermaid
flowchart LR
    E["Elliptic curve 11a1"] --> D["2-descent: every rational point is a double"]
    D --> H["Height descent: finite generation"]
    H --> R["Algebraic rank zero<br/>Verified in Lean"]
    E --> Q["Eta product on the imaginary axis"]
    Q --> I["Mellin transform at 1 is positive<br/>Verified in Lean"]
    I -.-> L["Identify the curve's central L-value<br/>Work in progress"]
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

For `389a1`, Lean checks that an integer combination of 378 Manin and Hecke rows is exactly 290 times the central modular symbol. It constructs the periods from a weight-two cusp form, computes the curve's coefficient at every power of two, and proves that a level-389 weight-two cusp form with matching coefficients would give an entire continuation of the curve's L-series that vanishes at $s=1$. The matching cusp form and an unconditional analytic rank calculation remain to be formalized. An independent rational-interval computation supports the rank bound under the classical newform identification. [Certificate and sign graph](ANALYTIC-389A1.md) · [Period and Euler-factor diagrams](EDGE-PERIODS.md)

## Local divisibility and saturation

Lean proves that restriction with a trace reflects divisibility by $n$ when the trace degree is coprime to $n$. A separate theorem shows how a family of local tests can certify saturation of a subgroup of an abelian group. At the good prime 19 of `389a1`, the two points $(0,0)$ and $(1,0)$ have the same triple after reduction, so the test modulo five detects the sum of their coefficients. Its kernel in the coefficient lattice has index five. [General theorems and an illustrated example](LOCAL-TORSION.md)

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
