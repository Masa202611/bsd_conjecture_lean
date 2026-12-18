# From prime traces to an order bound

How much of a modular form must we know to count its sign changes?
For [501029.a1](https://www.lmfdb.org/EllipticCurve/Q/501029/a/1), one
route to the upper bound started with three inputs. [The table reduction](Curve501029A1TraceTable.lean) now supplies the second in Lean.

| Input to [cap_reduction](BSDPrimeCap.lean) | Status at cap 881 |
| --- | --- |
| An exact-level modularity witness for the model | Open |
| A table matching the curve trace at every prime through 881 | [All 152 entries proved in Lean](TRACE-TABLE.md) |
| Nine integer scores above 10 on the generated columns | Minimum 68 in Python |

The theorem also checks the range conditions on the cap, here
$5000\le881^2$ and $881<501029$. Given the inputs, it produces one
normalized form with good trace agreement. Its modular L-function satisfies

$$
\operatorname{ord}_1 L\le 4,\qquad
\operatorname{ord}_1 L=4\iff L(1)=0\ \text{and}\ L''(1)=0.
$$

Neither equality on the right has been proved here. Transferring this to
the curve's L-function and proving the full BSD formula are further tasks.

## When an unknown coefficient costs no extra point count

Take $4435=5\cdot887$. We know $a_5=-3$. The trace at 887 is outside
the table. Counting at most two ordinates per abscissa bounds its
absolute value by 887. Multiplicativity gives $|a_{4435}|\le2661$.
For $961=31^2$, both factors are in range, so the recurrence gives
$a_{961}=a_{31}^2-31$. The subtraction matters at a repeated prime.

The [general proof](BSDPrimeCap.lean) works through any index $M$
with $M\le C^2$ below the level. If the largest prime factor $p$ exceeds
$C$, the cofactor $k$ is at most $C$, hence coprime to $p$. Otherwise,
the factorization uses only known primes. For index one the empty
product gives one. The two columns bound the coefficients of the
polynomial and its negative from below. Both derivative bounds follow
from the same lists. Thus the 5,000 coefficient comparisons follow from
the prime inputs and the model's trace bound.

Run `python -B check_prime_cap.py` to compare a largest-factor reconstruction
against the [earlier recurrence](check_501029_envelope.py). The full prefix
contains 669 prime indices. Only 152 traces enter the cap-881 reconstruction.
At 877 the last score is −1235. That failure concerns this certificate only.
The [score table](PRIME-ENVELOPES.md) describes the scaling.

## Why the tail needs two estimates

A small perturbation $\epsilon\sin(nx)$ has slope $\epsilon n$ at zero.
Small value errors alone could hide extra crossings. Write
$Q(x)=\sum_{j\ge0} a_{j+1}x^j$ and keep degrees zero through 4999.
For the omitted term $a_{5001+j}x^{5000+j}$, both its absolute value
and the absolute value of its derivative have a common upper bound

$$
7\cdot10^{-6}(0.993)^j,\qquad 0\le x\le0.992.
$$

The sum is 0.001. [Uniform summability](BSDUniformTail.lean) gives
continuity on the closed interval and termwise differentiation in its
interior. [Splitting off the prefix](BSDSeriesAssembly.lean) works
without dividing by $x$ at zero.

The [integrality argument](BSDIntegralHecke.lean) also treats the level
prime via the square of the eigenvalue. Trace determination identifies
the witnesses for the growth and order theorems. The
[q-expansion on the imaginary axis](Curve501029A1Assembly.lean) then
gives $f(it)=x Q(x)$ for $x=\exp(-2\pi t)$ in the required range.
This discharges the former series hypothesis for that same form.

## Where the analogy stops

The [certificate approach to verified approximation](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.ITP.2019.8)
separates proposing an approximation from checking it. Here a strict
margin can prove a sign even if some coefficients are unknown. An
interval around zero has a different logical meaning. To conclude exact
vanishing from a small bound, one possible research target would be an
independent positive lower bound for every nonzero normalized value.
Arbitrarily small nonzero reals defeat this inference without such a gap.
Assuming the desired leading coefficient formula to produce it would be circular.

[LMFDB's rigor statement](https://www.lmfdb.org/knowledge/show/rcs.rigor.ec.q)
does not cover the rank-four computation at this conductor.
[Naccarato](https://arxiv.org/abs/2611.21447) gives a conditional
rank-two-or-four result for families of twists under GRH.
[Calonge Fabregat](https://arxiv.org/abs/2611.09192) studies a
p-adic quotient for CM curves of rank two. Neither supplies the two
vanishing identities for this form.
