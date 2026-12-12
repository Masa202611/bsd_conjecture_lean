# Why one unknown coefficient does not block central vanishing

**Conditional result for 389a1.** Given an [exact-level modularity witness](EXACT-LEVEL.md),
the curve's own L-series has an analytic continuation to the open right
half-plane with a zero of positive finite order at 1. The proof leaves
the exact order and the construction of the witness open.

![Four columns of indices starting at 1, 2, 3 and 4. Multiplying by 389 moves one row down and divides the relative weight at the center by 389.](figures/split-factor.svg)

## Read down a column

Take the column starting at 2. The curve has the same coefficient, −2,
at indices 2, 778 and 302,642. Its [local polynomial at 389](Curve389A1BadEuler.lean)
is 1 − X. The reciprocal has coefficient 1 in every degree, so multiplying
an index by 389 leaves the curve coefficient unchanged.

For the modular form supplied by the witness, moving down a row multiplies
the coefficient by an unknown number c. In both series, moving down a row
also divides the term by the same factor, 389 raised to the power s.

## Compare the top rows

Every positive integer lies in exactly one column starting with an index
coprime to 389. Lean [compares the local polynomials](BSDIntegralEuler.lean)
for an arbitrary integral model at primes outside its discriminant.
[Multiplicativity](BSDAwayCoefficients.lean) then gives equality at every
top-row index for this witness.

Let F be the L-function of the form. Removing all lower rows from each
series leaves the same sum. On the half-plane of absolute convergence
used here, Re(s) > 2, this gives

$$
(1-389^{-s})L(E,s)=(1-c\,389^{-s})F(s).
$$

The [series proof](BSDDeletePrime.lean) also justifies restoring the
geometric columns. It proves absolute convergence for the curve on this
half-plane from the form's sum. It never sums the whole Dirichlet series
term by term at the center.

## Continue the corrected function

The [correction](BSDSplitContinuation.lean) defines

$$
A(s)=\frac{1-c\,389^{-s}}{1-389^{-s}}F(s).
$$

For Re(s) > 0 the denominator cannot vanish. At s = 1 the reciprocal of
the denominator is 389/388. The [period argument](Curve389A1ExactCentral.lean)
gives F(1) = 0, hence [A(1) = 0](Curve389A1SplitCentral.lean) for any c.
For an arbitrary c the numerator could introduce a zero. For example,
taking c = 389 makes it vanish at the center. The [prime-level proof](BSDPrimeFricke.lean)
forces c to be either 1 or −1 for this normalized eigenform. Thus the
numerator also stays nonzero for Re(s) > 0. Lean now proves that
[all zero multiplicities agree](Curve389A1OrderTransfer.lean) throughout
that half-plane. [How the sign constrains the central order](AXIS-389A1.md)

Finally, if every derivative of A vanished at 1, analyticity would make A
zero on the connected right half-plane. Uniqueness of the Dirichlet
coefficients would force its first coefficient to vanish, contradicting
the value 1. [The finite-order proof](BSDCentralOrder.lean) rules this out.
