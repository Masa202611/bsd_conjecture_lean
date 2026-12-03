# The algebraic rank of 11a1 by 2-descent

Lean proves rank zero for $E:y^2+y=x^3-x^2-10x-20$. A square-class calculation at the prime 2 makes doubling surjective, and a height argument gives finite generation. Fisher’s descent calculations also imply the rank-zero result for conductor 11. [Lean theorem](ElevenA1Rank.lean) · [Curve data](https://www.lmfdb.org/EllipticCurve/Q/11/a/2) · [Fisher](https://doi.org/10.1112/S0024611502013977)

```mermaid
flowchart LR
    P["Rational point P"] --> C["Square class of x(P) − α"]
    C --> I["Even valuations at all finite primes"]
    I --> U["Two global candidates: 1 and 1 − θ"]
    U --> Q["Reduction at 2 excludes 1 − θ"]
    Q --> Z["Every rational point is a double"]
    Z --> R["Rank zero"]
```

## 1. Choose the cubic field

Set $Y=y+1/2$ and $f(X)=X^3-X^2-10X-79/4$. The equation becomes $Y^2=f(x)$. Let $\theta$ be a root of $h(T)=T^3-2T^2+2$ and put $K=\mathbb Q(\theta)$. Eisenstein’s criterion at 2 gives irreducibility. The rational-root argument also works directly: substituting a reduced fraction $a/b$ forces both $a$ and $b$ to be even. Since $h$ is cubic, $[K:\mathbb Q]=3$. [Irreducibility in Lean](ElevenA1DescentPolynomial.lean)

$$
\alpha=2\theta^2-\frac72\theta,\qquad
\theta=\frac{192+2\alpha-16\alpha^2}{121}.
$$

These formulas give the two-way correspondence between roots of $h$ and $f$. In particular, $\mathbb Q(\alpha)=K$ and $f$ is the minimal polynomial of $\alpha$. [Root correspondence and discriminant in Lean](ElevenA1Descent.lean)

The discriminant of $h$ is $-44$. Thus $K$ has signature $(1,1)$, and the index of $\mathbb Z[\theta]$ in $\mathcal O_K$ is either 1 or 2. Index 2 would give $D_K=-11$. Minkowski’s theorem bounds the norm of a representative of each ideal class by $8\sqrt{|D_K|}/(9\pi)$ for this signature. This is less than 1 when $|D_K|=11$, a contradiction because the norm is a positive integer. Consequently $\mathcal O_K=\mathbb Z[\theta]$ and $D_K=-44$. For $|D_K|=44$ the same bound is less than 2, so there is a norm-one representative in every class and the class number is 1. The estimates follow from $\pi>3$, $\sqrt{11}<27/8$, and $\sqrt{44}<27/4$. [Minkowski’s bound and discriminants](https://www.jmilne.org/math/CourseNotes/ANT.pdf)

### A finite calculation rules out index 2

If the index were 2, the nonzero coset would have a representative $(a+b\theta+c\theta^2)/2$ for $a,b,c\in\{0,1\}$, with at least one coefficient equal to 1. Use $\theta^3=2\theta^2-2$ to compute the determinant of multiplication in the basis $(1,\theta,\theta^2)$.

| $(a,b,c)$ | Norm |
| --- | ---: |
| $(0,0,1)$ | $1/2$ |
| $(0,1,0),(0,1,1)$ | $-1/4$ |
| $(1,0,0),(1,1,0)$ | $1/8$ |
| $(1,0,1)$ | $17/8$ |
| $(1,1,1)$ | $19/8$ |

An algebraic integer has integer norm, so the index is 1.

### How Lean proves the ring of integers

For an algebraic integer $z=a+b\theta+c\theta^2$, take the traces of $z,z\theta,z\theta^2$. The resulting linear equations show that $22a,22b,22c$ are integers. Apply the denominator-2 check to $11z$ and the denominator-11 check to $z$. The trace conditions modulo 11 restrict the numerator residues to $(4t,3t,t)$. Their representative divided by 11 has norm $2t^3/11$. Integrality forces $11\mid t$ and eliminates the remaining denominator. [Ring of integers in Lean](ElevenA1IntegerRing.lean) · [Finite denominator checks](ElevenA1OrderResidues.lean)

```mermaid
flowchart LR
    A["Algebraic integer z"] --> B["Three traces<br/>22z has integer coordinates"]
    B --> C["Denominator 2 check<br/>11z has integer coordinates"]
    C --> D["Denominator 11 check<br/>z has integer coordinates"]
```

### How Lean proves class number one

Subtract integer coordinates to put any element in the cube $[-1/2,1/2]^3$. Divide each axis into 16 pieces to obtain 4,096 boxes. Each box admits an integer translate on which the absolute norm is less than 1, checked using interval arithmetic on the endpoints. The certificate multiplies coordinates by 32, so the homogeneous cubic norm scales by $32^3$. Lean checks both the existence of a translate for every box and the validity of the interval estimate throughout each box. Independent integer arithmetic in Python gives the uniform bound $4095/4096$. [Box certificate](ElevenA1NormCover.lean) · [Soundness of the interval estimate](ElevenA1NormCoverSound.lean) · [Python cross-check](check_order_norm_cover.py)

Apply this approximation to $x/d$ to find $q\in\mathcal O_K$ such that $|N(x-dq)|<|N(d)|$. In a nonzero ideal choose $d$ with the smallest positive absolute norm. The remainder for every $x$ in the ideal must be zero, so the ideal equals $(d)$ and the class number is 1. [Norm approximation](ElevenA1NormApproximation.lean) · [Principal ideals and class number one](ElevenA1PrincipalIdeals.lean)

A corner illustrates the effect of translating. The norm at $(-1/2,-1/2,-1/2)$ is $-19/8$. Adding 1 to the last coordinate gives norm $1/8$. The two values and the class-number result were also checked from a separate Lean file.

## 2. Reduce square classes to units

The usual 2-descent sends $P\ne O$ to $\delta(P)=[x(P)-\alpha]$ and sends $O$ to the trivial square class. It induces an injection from $E(\mathbb Q)/2E(\mathbb Q)$ into $K^\times/K^{\times2}$, with a local version over $\mathbb Q_p$. Irreducibility of $f$ ensures that $x(P)\ne\alpha$ at rational points. The norm satisfies $N_{K/\mathbb Q}(x(P)-\alpha)=f(x(P))=Y(P)^2$. [Cohen, Section 8.3.1](https://swc-math.github.io/aws/2006/06CohenExtract.pdf#page=149)

The norm is the determinant of multiplication by $x-\alpha$. Expanding each column using $\theta^3=2\theta^2-2$ gives the matrix in the basis $(1,\theta,\theta^2)$. [Matrix and determinant in Lean](ElevenA1DescentNorm.lean)

$$
\det\begin{pmatrix}x&4&1\\7/2&x&4\\-2&-1/2&x-1\end{pmatrix}
=x^3-x^2-10x-\frac{79}{4}=\left(y+\frac12\right)^2.
$$

### The trivial square class gives a half-point

For an affine point $P$ suppose $x(P)-\alpha=z^2$. Since $N(z)^2=Y(P)^2$, choose the sign of $z$ with $N(z)=-Y(P)$. The product $N(T+z)N(T-z)$ equals $-f(x(P)-T^2)$. Writing $N(T+z)=T^3+s_1T^2+s_2T-Y(P)$, comparison of the $T^4$ and $T^2$ coefficients gives the half-point $Q=(x(P)+s_2,-Y(P)-s_1s_2)$ in the completed-square coordinates. Lean checks that $Q$ is on the curve and its tangent gives $Q+Q=P$. [Norm-polynomial certificate](TwoDescentNormCertificate.lean) · [Halving in Lean](RationalTwoDescentHalving.lean)

```mermaid
flowchart LR
    A["x(P) − α = z²"] --> B["Multiply N(T+z) and N(T−z)"]
    B --> C["Read Q from the degree-4 and degree-2 coefficients"]
    C --> D["Q + Q = P"]
    D -->|"The descent map preserves addition"| A
```

For the converse, the square class of $Q+Q$ is $[x(Q)-\alpha]^2=1$. The point at infinity is the identity. Hence the kernel is $2E(\mathbb Q)$, yielding the injection on the quotient. [Descent map and injectivity in Lean](ElevenA1DescentInjective.lean)

For example $P=(16,-61)$ admits $z=-1-4\theta+3\theta^2/2$ with $z^2=16-\alpha$. The tangent at $(5,5)$ has slope 5 and gives $(5,5)+(5,5)=(16,-61)$. Both calculations were checked from a separate Lean file.

### Odd primes

At an odd prime $p$, $\alpha$ is integral at every prime above $p$. If $v_p(x)<0$, comparing the smallest valuations in the Weierstrass equation gives $2v_p(y)=3v_p(x)$. Thus $v_p(x)$ and $v_{\mathfrak p}(x-\alpha)$ are even.

If $x$ is integral at $p$, any prime ideal dividing $x-\alpha$ has $\overline\alpha=\overline x\in\mathbb F_p$. For $p\ne11$ the inverse coordinate transformation has invertible denominator 121, so $\overline x$ determines $\overline\theta$ uniquely in $\mathbb F_p$. Since $\mathcal O_K=\mathbb Z[\theta]$, at most one prime ideal satisfies this condition and its residue degree is 1. At $p=11$, $h(T)\equiv(T-3)(T-5)^2$. The two roots give distinct values $2$ and $5$ of $\overline\alpha$, with the same uniqueness and residue degree. The square norm forces the exponent at that single prime ideal to be even.

### Clearing denominators in Lean

Write $x=A/d^2$ and $y=B/d^3$ with $\gcd(A,d)=1$. The two sides of the original equation have denominators $\operatorname{den}(y)^2$ and $\operatorname{den}(x)^3$. Clearing denominators leaves a leading power modulo the original denominator, so cancellation cannot occur. The coprimality of the exponents 2 and 3 gives a common $d$. [Coordinate denominators in Lean](ElevenA1RationalDenominators.lean)

In the integral basis use $b=2\alpha=4\theta^2-7\theta$ and the identity $121\theta=192+b-4b^2$. This holds in every characteristic. At characteristic 11 the two roots give $b=4$ and $b=10$, so $b$ still determines $\theta$ uniquely. [Recovering the root in residue fields](ElevenA1ResidueRoots.lean)

The integral numerator
$\gamma=2d^2(x-\alpha)=2A+7d^2\theta-4d^2\theta^2$
has norm $2(2B+d^3)^2$. If an odd-characteristic reduction kills both $\gamma$ and $d$, it kills $2A$ and therefore $A$, contradicting $\gcd(A,d)=1$. Thus $b=2A/d^2$ is forced in this residue field and determines $\theta$. [Numerator and norm](ElevenA1DescentNumerator.lean) · [Nonvanishing denominator](ElevenA1ResidueRoots.lean)

For odd characteristic the recovered $\theta$ lies in the prime field, which then equals the full residue field. In characteristic 2, $h$ reduces to $T^3$ and $\theta$ maps to 0. For any rational prime $p$, at most one prime ideal above $p$ divides $\gamma$, and its absolute norm is $p$. Lean proves these facts and reads the multiplicity of an irreducible factor of absolute norm $p$ directly from $v_p(2(2B+d^3)^2)$. Hence the exponents at odd primes are even. [Residue fields](ElevenA1PrimeResidue.lean) · [Prime ideals and absolute norms](ElevenA1PrimeIdealSupport.lean) · [Prime-factor exponents](ElevenA1FactorParity.lean)

### The prime 2

The identity $\theta^3=2(\theta-1)(\theta+1)$, together with explicit inverses for $\theta-1$ and $\theta+1$, gives $(2)=(\theta)^3$. The element $\theta$ is prime of absolute norm 2. Its exponent in $\gamma$ is $1+2v_2(2B+d^3)$, so multiplying by $\theta$ makes all prime exponents even. Write $\theta\gamma=uw^2$, where $u$ is a unit, and write $2v=\theta^3$ for a second unit $v$. Restoring the denominator gives $x-\alpha=vu(w/(\theta^2d))^2$. Lean checks the identity for every affine rational point. [Ramification at 2](ElevenA1RamificationAtTwo.lean) · [Restoring the denominator](ElevenA1SquareNumerator.lean)

The classical local argument uses good reduction and $\#E(\mathbb F_2)=5$. Reduction is surjective, and doubling is bijective on a group of order 5. Subtracting $2Q$ for a suitable $Q$ therefore gives a point reducing to infinity. Its square class is trivial at infinity. Otherwise the valuation of $x$ is a negative even integer $-2m$, with $m\ge1$. Then

$$
2^{2m}(x-\alpha)=2^{2m}x-2^{2m}\left(2\theta^2-\frac72\theta\right)
\equiv 1\pmod 2.
$$

The first term is an odd 2-adic unit, and the second is divisible by 2. This represents the local square class by a unit congruent to 1 modulo 2. [Reduction at a good prime](https://websites.umich.edu/asnowden/teaching/2013/679/L08.html) · [Lean point count](ElevenA1Local.lean)

## 3. Exclude the nontrivial unit class

The resulting representative is the product of a unit and a square. Since $N(x-\alpha)=(y+1/2)^2>0$, the unit has norm $+1$. [Norm-one condition in Lean](ElevenA1SquareNumerator.lean)

Dirichlet’s theorem gives four unit square classes. The roots of unity are $\pm1$ and $N(-1)=-1$, leaving two classes of norm $+1$. The unit $\beta=1-\theta$ has norm $h(1)=1$. In

$$
\mathcal O_K/(2)\cong\mathbb F_2[T]/(T^3),
$$

a square has zero coefficient of $T$, whereas $1-T$ has a nonzero coefficient. Thus the two norm-one candidates are $1$ and $\beta$. The completion at the unique prime above 2 has the same quotient modulo 2. If $\beta$ belonged to the local square class of a unit congruent to 1, a unit square root of their ratio would make $1-T$ a square in the quotient. This rules out $\beta$. [Dirichlet’s unit theorem](https://www.jmilne.org/math/CourseNotes/ANT.pdf) · [Nonsquare modulo $T^3$ in Lean](ElevenA1Descent.lean)

### The integral reduction used in Lean

Lean works directly modulo $\theta^2$. In this quotient, $2=0$, $\theta\ne0$, and $\theta^2=0$. The basis $(1,\theta,\theta^2)$ shows that every square reduces to $0$ or $1$. In particular $1-\theta$ is a nonsquare. [Square test in the quotient ring](ElevenA1UnitReduction.lean)

| Parity of $d$ | Multiply by | Integral element $q$ | Residue of $q$ |
| --- | --- | --- | --- |
| $d=2k$ | $d^2$ | $A-8k^2\theta^2+14k^2\theta$ | $A\equiv1$, since $\gcd(A,d)=1$ |
| $d$ odd | $(\theta d)^2$ | $A\theta^2-2d^2\theta^4+7d^2(\theta^2-1)$ | $-7d^2\equiv1$ |

If $x-\alpha=uw^2$, multiplying by the chosen square $s^2$ gives $q=u(sw)^2$. The unit property implies that $(sw)^2$ is integral, and hence $sw$ is integral. As $q$ reduces to $1$, the square factor reduces to $1$, and so does $u$. [Denominator parity and reduction of the unit](ElevenA1UnitReduction.lean)

If the norm-one units are generated by $e$, then $e$ has nontrivial residue because the norm-one unit $1-\theta$ does. The residue of every unit squares to $1$, so $e^n$ has residue $1$ only when $n$ is even. Lean first proves with this cyclicity hypothesis that every rational point is a double. [Unit square test and doubling](ElevenA1UnitReduction.lean) · [Kernel of the descent map](ElevenA1DescentInjective.lean)

### Dirichlet’s theorem supplies cyclicity

The polynomial has at most one real root. The degree formula $r_1+2r_2=3$ then gives signature $(1,1)$. Dirichlet’s theorem writes any unit as a power of one free generator times torsion. The torsion is $\{\pm1\}$ because the field degree is odd. Dividing each unit by its norm sign defines a homomorphism onto the norm-one units, so applying it to the generator yields one generator for that group. Lean proves this and discharges the cyclicity hypothesis. [Real embeddings in Lean](ElevenA1RealRoot.lean) · [Unit group and halving in Lean](ElevenA1UnitGroup.lean) · [Mathlib’s Dirichlet theorem](https://leanprover-community.github.io/mathlib4_docs/Mathlib/NumberTheory/NumberField/Units/DirichletTheorem.html#NumberField.Units.exist_unique_eq_mul_prod)

## 4. Deduce rank zero

As every rational point is a double, $E(\mathbb Q)/2E(\mathbb Q)$ is trivial and therefore finite. The height measures the size of the coordinates. Its sublevel sets are finite by Northcott’s property, and it satisfies an approximate parallelogram law. Mathlib’s height descent applied to these facts gives finite generation of $E(\mathbb Q)$. [Heights in Mathlib](https://leanprover-community.github.io/mathlib4_docs/Mathlib/NumberTheory/Height/EllipticCurve.html) · [Finite generation in Lean](ElevenA1Rank.lean)

### Why a free direction would prevent surjective doubling

```mermaid
flowchart LR
    subgraph Z["One free coordinate"]
        A["Integers"] -->|"Double"| B["…, −4, −2, 0, 2, 4, …"]
        B --> C["1 has no preimage"]
    end
    subgraph F["Illustration: an odd finite group"]
        D["Residues 0, 1, 2, 3, 4 modulo 5"] -->|"Double"| E["0, 2, 4, 1, 3"]
        E --> G["Every residue has a preimage"]
    end
```

The quotient of $E(\mathbb Q)$ by torsion is free abelian, and doubling remains surjective on it. If it had a basis vector, doubling would have to reach the coordinate $1$ in that direction. The left panel shows the contradiction. The right panel illustrates why finite odd-order behavior is compatible with surjective doubling. The Lean proof uses finite generation and surjective doubling without computing the torsion order. The final theorem is `BSD.ElevenA1.rationalPoints_finrank_eq_zero`. [Rank zero in Lean](ElevenA1Rank.lean)
