# Can a pair of scale differences certify a lower bound?

Research check on 13 December 2026. The [general problem](https://www.claymath.org/millennium/birch-and-swinnerton-dyer-conjecture/) remains open. The results below concern the analytic order of a modular L-function. They do not supply an elliptic curve with proved analytic rank four.

## What changed in the evidence

The search covered arXiv, the LMFDB reliability notes, and public Lean work, including a targeted search for December updates. I found no verified result settling the complex second derivative for [501029.a1](https://www.lmfdb.org/EllipticCurve/Q/501029/a/1). This is a search finding, not a priority claim.

| Source | What is useful here | Boundary on applying it |
| --- | --- | --- |
| [Naccarato, 16 November](https://arxiv.org/abs/2611.21447), [discussion of the lower bound](https://arxiv.org/pdf/2611.21447#page=2) | Under GRH, the preprint obtains infinitely many quadratic twists of each rational elliptic curve with analytic rank in the pair 2 and 4. | A family result leaves both possibilities open for a specified curve. A fixed numerical tolerance cannot certify vanishing. |
| [Calonge Fabregat, 6 November](https://arxiv.org/abs/2611.09192) | Compares rank-two classes and a two-variable p-adic coefficient, identifying a proposed comparison with the complex second derivative. | The family has complex multiplication and the comparison with the complex quotient is conjectural. The LMFDB lists 501029.a1 without CM. |
| [Banwait, 8 September](https://arxiv.org/abs/2609.08431) | A p-adic unit test for the normalized second coefficient connects a regulator and a primary part of Sha. | The rank-two CM and prime hypotheses matter. A p-adic unit test cannot simply be read as a vanishing test over the complex numbers. |
| [Wan, Xiang and Xu, 22 November](https://arxiv.org/abs/2611.29641) | The preprint treats the refined formula for CM elliptic curves over the rationals in analytic rank one. | Neither the rank nor the CM hypothesis covers the proposed rank-four comparison. |
| [ECCompute project](https://shoal.club/shoal/birch-swinnerton-dyer) | The project reports Lean certificates of algebraic rank lower bounds. Compare the independence data against the local tests for [389a1](Curve389A1PairedReduction.lean). | Project report only. No external proof was imported or rerun here. The independence of rational points gives no general lower bound on analytic order without an additional theorem. |

The [database reliability statement](https://www.lmfdb.org/knowledge/show/rcs.rigor.ec.q) distinguishes reported rank four from a proof that excludes two. The task is to make a lower bound independently of the algebraic rank.

## What Lean verifies

For a positive-weight cusp form write

$$
M_j(f)=\int_0^\infty(\log t)^j f(it)\,dt.
$$

[BSDLogMomentOrder](BSDLogMomentOrder.lean) identifies these integrals with derivatives of the completion at one. The nonvanishing normalization factor preserves order. For a prime-level weight-two form with the stated coefficient relation and eigenvalue $c$, the first nonzero index $j$ must satisfy $c=(-1)^j$. Consequently only the allowed parity below a proposed bound needs testing. This does not assert that every derivative of the other parity vanishes in an unscaled completion.

For positive sign the bound of four needs just $M_0=M_2=0$. The [earlier upper bound](ORDER-501029.md) and both lower tests are now statements about the **same form** in [combined_tests](Curve501029A1Lower.lean). Its exact-level witness, series identities and polynomial margins remain inputs.

## An operation from signal processing

A discrete difference removes constants, and repeating the operation removes higher polynomial trends. The connection between zeros of filter symbols and vanishing moments appears in [Selesnick's discussion of wavelet filters](https://eeweb.engineering.nyu.edu/iselesni/hddwt/hddwt.pdf#page=4). Move the difference to log time. The Jacobian compensates for the change in width.

$$
D_u g(t)=g(t)-e^u g(e^u t),\qquad
\mathcal M(D_u^r g)(s)=(1-e^{(1-s)u})^r\mathcal M g(s).
$$

[BSDScaleDifference](BSDScaleDifference.lean) proves this identity with convergence hypotheses. Each nonzero real step gives a simple zero of the multiplier at one. Adding two such terms preserves the lower bound, with possible extra cancellation.

**An obstruction before any search for witnesses.** A single step forces zeros at $s=1-2\pi i n/u$ for all integers $n$, wherever the input transform converges. A nonzero value there refutes that step. [BSDScaleObstruction](BSDScaleObstruction.lean) proves that steps 1 and any irrational number have no common multiplier zero except one. This statement removes one obstacle. It gives no existence or norm bound for the underlying functions. In particular, near coincidences at large imaginary arguments can still make inversion unstable.

## Replacing exact decomposition by a controlled limit

For an approximant $a=D_u^r g+D_v^r h$ and $j<r$, the following bound is formalized with integrability, decay, and analyticity conditions in [BSDScaleApproximation](BSDScaleApproximation.lean).

$$
|M_j(f)|\le\int_0^\infty |(\log t)^j(f(it)-a(t))|\,dt .
$$

The approximant can depend on the index and tolerance. For level 501029 it suffices to produce approximants for $j=0,2$ separately at **every** positive tolerance with $r=4$. A single successful run yields a numerical inequality. The universal quantifier supplies exact vanishing. A finite mesh alone leaves the tails and between-sample error uncontrolled.

### A falsifiable next experiment

On log time $x=\log t$, use density $e^x f(ie^x)$ so the measure is $dx$. Try compactly supported piecewise-polynomial inputs for both shifts. First reproduce the signed stencil $(1,-4,6,-4,1)$, and check that the perturbed stencil $(1,-5,8,-5,1)$ cannot have arbitrarily small weighted error at degree two. Its second moment is $-2$, giving a positive error floor in the discrete analogue. These examples are [analytic models](BSDFiveMasses.lean), not elliptic curves.

For the real form, the research hypothesis is that its arithmetic relations can produce a sequence with a provable vanishing bound on the weighted residual. Proving a bound along a sequence tending to zero would give a certificate. Fitting more sample points, assuming BSD, or assuming the desired moments vanish would leave the central difficulty intact. A rigorous nonzero lower bound on either moment would refute this route for the candidate. Failure of one finite fitting algorithm alone would not.

Even after that step, one must verify the exact-level arithmetic input, the series and interval hypotheses, and transfer the order to the elliptic curve. The algebraic rank comparison, finiteness of Sha, and the leading term formula have separate proof obligations.
