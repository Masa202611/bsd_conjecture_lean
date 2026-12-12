# Research notes for the Birch and Swinnerton–Dyer conjecture in Lean

The project began on December 1, 2026. For `11a1`, Lean proves algebraic rank zero. The analytic work studies the corresponding eta product and its central Mellin integral. The general goals are rank equality over $\mathbb Q$, finiteness of the Tate–Shafarevich group, and the leading coefficient formula. The known rank-zero and rank-one theorems provide landmarks. [Verification log](PROGRESS.md) · [Algebraic proof](DESCENT-11A1.md) · [Analytic proof guide](ANALYTIC-11A1.md) · [Clay Mathematics Institute](https://www.claymath.org/millennium/birch-and-swinnerton-dyer-conjecture/)

## 1. One curve, two ways to measure it

An elliptic curve over $\mathbb Q$ is a nonsingular cubic with a distinguished point at infinity. Its rational points form a finitely generated group, by Mordell–Weil. The algebraic rank $r$ counts independent directions of infinite order. Taking more multiples of a point cannot create a new independent direction.

One can also reduce the equation modulo a prime $p$. At a prime of good reduction, the local trace $a_p=p+1-\#E(\mathbb F_p)$ contributes a local factor to the Hasse–Weil L-function. BSD relates the order of vanishing of this function at $s=1$ to the group of rational points. [Wiles’s problem description](https://www.claymath.org/library/monographs/MPPc.pdf#page=48) · [Mathlib’s elliptic-curve L-function](https://leanprover-community.github.io/mathlib4_docs/Mathlib/AlgebraicGeometry/EllipticCurve/LFunction.html)

```mermaid
flowchart LR
    E["An elliptic curve over Q"] --> Q["Add rational points"]
    E --> F["Count points over finite fields"]
    Q --> R["Number of independent directions<br/>Algebraic rank"]
    F --> L["Assemble the L-function"]
    L --> O["Order of vanishing at s = 1<br/>Analytic rank"]
    R <-->|"BSD rank equality"| O
```

The rank statement is $\operatorname{ord}_{s=1} L(E,s)=\operatorname{rank}_{\mathbb Z} E(\mathbb Q)$. The refined conjecture asserts finiteness of $\mathrm{Sha}(E/\mathbb Q)$ and, for rank $r$, the identity

$$
\frac{L^{(r)}(E,1)}{r!}
 = \frac{\Omega_E\,\operatorname{Reg}(E)\,|\mathrm{Sha}(E/\mathbb Q)|\,\prod_{p<\infty}c_p}
 {|E(\mathbb Q)_{\mathrm{tors}}|^2}.
$$

Here $\Omega_E$ is the real period over all real components, $\operatorname{Reg}(E)$ is the determinant of the height pairing, and $c_p$ is the Tamagawa number at a finite prime. The Tate–Shafarevich group encodes torsors that have points everywhere locally, including those with no global point. The torsion subgroup consists of the rational points of finite order. [Wiles’s problem description](https://www.claymath.org/library/monographs/MPPc.pdf#page=48) · [Jetchev–Skinner–Wan](https://arxiv.org/abs/1512.06894)

### Count points for 11a1

For $y^2+y=x^3-x^2-10x-20$, all four affine pairs in $\mathbb F_2^2$ satisfy the equation. Including infinity gives five points and $a_2=3-5=-2$. At a good prime the local polynomial is $1-a_pT+pT^2$. The following counts were reproduced with integer arithmetic and checked against the LMFDB. [Curve data](https://www.lmfdb.org/EllipticCurve/Q/11/a/2) · [Local factors and q-expansion](https://www.lmfdb.org/EllipticCurve/Q/11/a/)

| $p$ | $\#E(\mathbb F_p)$ | $a_p$ | Local polynomial |
| ---: | ---: | ---: | --- |
| 2 | 5 | −2 | $1+2T+2T^2$ |
| 3 | 5 | −1 | $1+T+3T^2$ |
| 5 | 5 | 1 | $1-T+5T^2$ |
| 7 | 10 | −2 | $1+2T+7T^2$ |

Lean computes the discriminant $-11^5$, counts the affine solutions on $z=1$, and shows that the nonzero solutions on $z=0$ all represent $(0:1:0)$. At the bad prime 11, translating the singular point $(5,5)$ gives $(v-5u)(v+5u)-u^3=0$ with two distinct tangent directions. The local polynomials in the table come from the point counts. The comparison with Mathlib’s local minimal model is now proved at [good primes](ElevenA1GoodEuler.lean) and [at 11](ElevenA1ActualEuler.lean). A finite sample of local values also leaves open the analytic continuation near $s=1$. [Local calculations in Lean](ElevenA1Local.lean) · [Mathlib local polynomials](https://leanprover-community.github.io/mathlib4_docs/Mathlib/AlgebraicGeometry/EllipticCurve/LFunction.html)

## 2. Established methods and their limits

| Method | What it gives | What remains for formalization or generalization |
| --- | --- | --- |
| Modularity and analytic continuation | Modularity identifies the L-function of an elliptic curve over $\mathbb Q$ with that of a weight-two form and supplies analytic continuation and a functional equation. [Breuil–Conrad–Diamond–Taylor](https://doi.org/10.1090/S0894-0347-01-00370-8) · [Wiles](https://www.claymath.org/library/monographs/MPPc.pdf#page=48) | The algebraic rank comparison is a further theorem. Lean needs the identities linking local factors, Dirichlet series, and analytic functions. |
| Heegner points, heights, and Euler systems | Gross–Zagier relates the central derivative to the height of a Heegner point. Together with Kolyvagin’s work this gives rank equality and finite $\mathrm{Sha}$ in analytic ranks 0 and 1. Euler systems are families of cohomology classes related by norm maps. [Gross–Zagier](https://doi.org/10.1007/BF01388809) · [Kolyvagin](https://www.mathnet.ru/eng/im1191) · [Wiles](https://www.claymath.org/library/monographs/MPPc.pdf#page=49) | At rank at least 2 both the value and the first derivative vanish. A construction of one nonzero point gives no bound on the number of independent directions. |
| Iwasawa theory and $p$-adic analysis | Towers of $p$-power extensions let one compare Selmer groups with $p$-adic L-functions. Jetchev–Skinner–Wan prove the $p$-part of the formula in analytic rank one for semistable curves at good primes $p\ge5$ with irreducible $E[p]$. Burungale and collaborators include additional supersingular cases. [Kato](https://www.numdam.org/article/AST_2004__295__117_0.pdf) · [Skinner–Urban](https://www.math.columbia.edu/~urban/eurp/MC.pdf) · [Jetchev–Skinner–Wan](https://arxiv.org/abs/1512.06894) · [Burungale et al.](https://arxiv.org/abs/2409.01350) | Combining the $p$-parts requires checking the hypotheses at each prime, including 2 and bad primes, and comparing with the complex L-value. |
| Converse results from Selmer groups | The $p^\infty$-Selmer group carries both rational-point and local cohomological information. Burungale–Tian prove a rank-zero $p$-converse. Their November 2026 preprint reports nonvanishing of $L(E,1)$ for curves with abelian 2-division field and finite $2^\infty$-Selmer group. [Annals paper](https://annals.math.princeton.edu/2026/203-1/p01) · [Preprint](https://arxiv.org/abs/2611.11566) | Rank zero alone gives no control of the full Selmer group. Track the direction of implication and the hypotheses controlling $\mathrm{Sha}[p^\infty]$. |
| Higher-rank Euler, Kolyvagin, and Stark systems | Exterior powers and determinants encode several independent directions. Burns–Kurihara–Sano formulate conjectures about derivatives of Kato’s zeta element and establish results on its order of vanishing under technical hypotheses. [Burns–Sakamoto–Sano](https://arxiv.org/abs/1805.08448) · [Burns–Kurihara–Sano](https://www.jstage.jst.go.jp/article/jmath/76/3/76_855/_article/-char/en) | The comparison with the order of vanishing of the complex $L(E,s)$ must be proved independently to avoid circular reasoning. |
| Function fields and arithmetic geometry | Ulmer constructs explicit high-rank families over function fields satisfying BSD. An elliptic surface and Frobenius give a shared geometric object for rank and zeros. [Ulmer](https://arxiv.org/abs/math/0109163) | Applying the strategy over $\mathbb Q$ requires a corresponding object and a comparison theorem. |
| Arithmetic statistics | Bhargava–Shankar bound average ranks using invariant theory and lattice-point counts. Poonen–Rains model Selmer groups using intersections of random maximal isotropic subspaces. [Bhargava–Shankar](https://arxiv.org/abs/1006.1002) · [Poonen–Rains](https://arxiv.org/abs/1009.0287) | Density and average results help design test sets. Individual curves still require individual proofs. |

A November 2026 preprint by Wan, Xiang, and Xu states a leading-coefficient result for rational elliptic curves with complex multiplication and analytic rank one. A separate October 2026 preprint states analytic rank zero and one densities of $1/2$ in quadratic twist families, along with $2$-converse results. These are reports of the claims in their public preprints. The results cited here do not settle the comparison at high rank. [Wan–Xiang–Xu v1](https://arxiv.org/abs/2611.29641v1) · [October manuscript](https://raw.githubusercontent.com/openai/math/main/preprints/Goldfelds-analytic-density-conjecture-and-the-2-converse-for-elliptic-curves-October-7-2026/build/main.tex) · [Burungale–Tian v1](https://arxiv.org/abs/2611.11566v1)

**A concrete rank-two gap.** At $t=s-1$, both $t^2$ and $t^4$ satisfy the same even symmetry and have different vanishing orders. For rank two, one needs $L(E,1)=L'(E,1)=0$ and $L''(E,1)\ne0$, plus two independent arithmetic directions and an upper bound. A functional equation supplies parity. A transfer from Selmer parity to algebraic rank has its own hypotheses. [Wiles](https://www.claymath.org/library/monographs/MPPc.pdf#page=48) · [Dokchitser–Dokchitser](https://arxiv.org/abs/0906.1815) · [Mathlib’s derivative test for order](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Analysis/Analytic/Order.html#analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero)

## 3. Methods borrowed from other fields

| Source | What carries over | How to test the analogy |
| --- | --- | --- |
| Philology and critical editions | A TEI apparatus links readings to witnesses. Record each curve, prime, observed value, and calculation as linked evidence and group calculations that share a source. [TEI Critical Apparatus](https://tei-c.org/release/doc/tei-p5-doc/en/html/TC.html) | Manuscript variants reflect transmission. Local factors are determined by the curve. Vary the available evidence and check which conclusions still follow. |
| Philosophy of mathematics | Lakatos’s proofs and refutations suggest looking for a small counterexample first. Test a vacuous quantifier over analytic continuations, an identically zero function, and a conversion that sends infinite order to zero. [Lakatos](https://www.cambridge.org/core/books/proofs-and-refutations/authors-introduction/1CE19920411A8AB34725BB01E9C98FF9) | Identify whether a counterexample challenges the written definition or the mathematical statement. A sound definition still leaves the arithmetic proof to be supplied. |
| Digital provenance | Record what operation produces an artifact and what it uses, as in PROV-O. Track a common source if Sage and the LMFDB give the same datum. [W3C PROV-O](https://www.w3.org/TR/prov-o/) · [LMFDB reliability notes](https://www.lmfdb.org/knowledge/show/rcs.rigor.ec.q) | Versioned inputs preserve evidence provenance. A Lean term and a table entry carry different evidence for a theorem. |
| Numerical computation and proof certificates | Use external calculations to find a candidate and have Lean check intervals, truncation errors and model agreement. An interval excluding zero certifies nonvanishing. [Arb](https://arxiv.org/abs/1611.02831) · [Certified rings of integers](https://arxiv.org/abs/2409.18030) · [LeanCert](https://docs.leancert.io/) | An interval containing zero cannot certify vanishing. Exact modular symbols or a functional equation can supply a vanishing statement. |
| Machine-learning exploration | Murmurations detect patterns in prime coefficients across families. Tools such as AlphaProof motivate library search and candidate selection. [Murmurations](https://arxiv.org/abs/2204.10140) · [AlphaProof](https://www.nature.com/articles/s41586-025-09833-y) | Hold out entire families to test predictions and check candidate proofs independently of the model. |

### Controlled experiment: matching primes, different ranks

Consider the twists $E_1:y^2=x^3-x$ and $E_{34}:y^2=x^3-1156x$. Enumerating all coordinates at common good primes 3, 5, 7, and 11 gives the same four local factors. The traces first diverge at 13, with point counts 8 and 20. LMFDB lists ranks 0 and 2. The plotted traces come from the point count. [LMFDB 32.a3](https://www.lmfdb.org/EllipticCurve/Q/32/a/3) · [LMFDB 18496.j3](https://www.lmfdb.org/EllipticCurve/Q/data/18496.j3)

```mermaid
xychart-beta
    title "Two quadratic twists at the same good primes"
    x-axis "Prime p" [3, 5, 7, 11, 13]
    y-axis "Local trace" -7 --> 7
    line [0, -2, 0, 0, 6]
    line [0, -2, 0, 0, -6]
```

| Common good prime $p$ | 3 | 5 | 7 | 11 | 13 |
| --- | ---: | ---: | ---: | ---: | ---: |
| $a_p(E_1)$ | 0 | −2 | 0 | 0 | 6 |
| $a_p(E_{34})$ | 0 | −2 | 0 | 0 | −6 |

At the bad prime 2 both local polynomials are $1$, and both curves have functional-equation sign $+1$. For $E_{34}$, $w_2=-1$ and $w_{17}=+1$, and the real sign is $-1$. Thus the first five prime factors and the functional-equation sign do not determine the rank for this pair. Run `python plot_local_traces.py` to reproduce the counts and figure. Pillow is used for drawing. [LMFDB 32.a](https://www.lmfdb.org/EllipticCurve/Q/32/a/) · [32.a functional equation](https://www.lmfdb.org/L/EllipticCurve/Q/32/a/) · [18496.j local factors](https://www.lmfdb.org/EllipticCurve/Q/18496/j/) · [Dokchitser–Dokchitser](https://arxiv.org/abs/0906.1815)

> **Working hypothesis.** Further pairs from the same twist family with matching local factors and root numbers may help isolate which evidence a proposed proof uses. This pair establishes the limitation for the displayed primes and sign.

## 4. Formalization plan

| Starting point | Existing Lean material | Obligation |
| --- | --- | --- |
| Rational point groups | Mathlib’s affine group and Stoll’s project on Mordell–Weil and explicit descent. [Mathlib’s point group](https://leanprover-community.github.io/mathlib4_docs/Mathlib/AlgebraicGeometry/EllipticCurve/Affine/Point.html) · [Stoll’s project](https://github.com/MichaelStollBayreuth/EllipticCurves) | Match curve models, types, and imports. Verify the algebraic rank of the identified group. |
| L-functions and zeros | Mathlib’s `WeierstrassCurve.LFunction`, `WeierstrassCurve.LSeries`, and `analyticOrderAt`. [L-functions](https://leanprover-community.github.io/mathlib4_docs/Mathlib/AlgebraicGeometry/EllipticCurve/LFunction.html) · [Analytic order](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Analysis/Analytic/Order.html) | Identify the series on $\operatorname{Re}s>3/2$ with its analytic continuation. Verify that the completion factor is analytic and nonzero near one, and compare natural rank with order in `ℕ∞`. |
| BSD statements | Lean Millennium Prize Problems supplies `ClayBirchSwinnertonDyer` and versions of the refined statement. [LeanDojo statement](https://github.com/lean-dojo/LeanMillenniumPrizeProblems/blob/main/Problems/BirchSwinnertonDyer/Millennium.lean) | Check that the continued function and every arithmetic quantity in the refined statement are tied to the curve. |
| Related projects | LeanBridge records LMFDB invariants and certificates. Imperial’s FLT project documents dependencies involving modularity lifting. [LeanBridge](https://cbirkbeck.github.io/LeanBridge/) · [FLT roadmap](https://github.com/ImperialCollegeLondon/FLT/blob/main/GENERAL.md) | Establish where existing theorems can be reused, with their exact hypotheses. |

1. Fix the same curve in both branches. Test a missing continuation witness, an identically zero function, and mismatched curve types.
2. Verify local factors with attention to infinity, the treatment of 2, and bad reduction at 11. Audit proof dependencies with `#print axioms`. [Lean proof validation](https://lean-lang.org/doc/reference/latest/ValidatingProofs/)
3. Treat the two branches for `11a1` independently. Analytic options include an exact modular-symbol calculation or a bound with rigorous errors. Further test cases are LMFDB `37.a1` for rank one and `389.a1` for rank two. [Cremona’s algorithms](https://johncremona.github.io/book/chapter1.html) · [Dokchitser’s L-value computations](https://arxiv.org/abs/math/0207280) · [37.a](https://www.lmfdb.org/EllipticCurve/Q/37/a/) · [389.a](https://www.lmfdb.org/EllipticCurve/Q/389/a/)
4. Use the case studies to isolate theorems needed at higher rank, including independent points, Selmer upper bounds, and the comparison of complex and $p$-adic invariants.

```mermaid
flowchart LR
    W["Same curve model"] --> A["Algebraic branch<br/>Independent points and an upper bound"]
    W --> B["Analytic branch<br/>Vanishing and nonvanishing"]
    A --> P["Check both branches in Lean"]
    B --> P
    P --> C["Rank equality for one curve"]
    C -.-> H["Identify obligations for a broader theorem"]
```
