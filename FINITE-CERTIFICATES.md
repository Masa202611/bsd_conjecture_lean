# Three finite tests on the road to BSD

## 11a1 · Why ten factors suffice

Write $B_r(n)=\prod_{i=1}^n(1-X^{ri})^2$. Lean defines the degree $d$ coefficient of the formal product $F$ using $XB_1(d)B_{11}(d)$ and proves that both cutoffs can independently increase without changing that coefficient.

```mermaid
flowchart LR
    A["Target degree 11"] --> B["Remove leading X. Seek degree 10"]
    B --> C["Every exponent in block 11 starts above 10"]
    C --> D["Keep factors 1 through 10 of block 1"]
    D --> E["Lean verified coefficient 1"]
    E --> G["Coefficient of any normalized level-11 cusp form"]
```

Multiplication by $1-X^k$ updates each entry by $c_d\mapsto c_d-c_{d-k}$, with negative indices set to zero. Applying this twice accounts for the square. The proof connects this integer algorithm to formal power series over any commutative ring. At the boundary, dropping the tenth squared factor would give 3 instead of 1 over the integers.

[Formal proof](ElevenA1EtaCoefficient.lean) · [Where the bad prime enters](ElevenA1CoefficientComparison.lean)

## 389a1 · Two local tests distinguish all residue pairs

| Field | Condition for local divisibility by 5 | Surviving pairs modulo 5 |
| --- | --- | --- |
| 19 elements | $u+v=0\pmod 5$ | 5 |
| 2 elements | $u-2v=0\pmod 5$ | 5 |
| Both | $u=v=0\pmod 5$ | 1 |

For example, $(1,-1)$ passes the first test and fails the second. Repeating the first test would miss exactly the same direction. The determinant is $-3$, a unit modulo 5. The [general determinant argument and point computations](Curve389A1PairedReduction.lean) concern the two displayed combinations of finite-field points. Applying them to arbitrary rational points still requires compatible reduction maps and separate global arguments.

## Mellin transforms · A bound from finitely many cuts

For a finite set $S$ of positive cuts, use

$$
P(x)=\prod_{a\in S}(x-\log a).
$$

Each cut to the right of $t$ contributes a minus sign to $P(\log t)$. If the continuous real kernel $w$ has the matching weak sign off the cuts, the weighted product is nonnegative. One nonzero value off the cuts makes it positive on an interval. Under the stated decay hypotheses at zero and infinity, the first $|S|+1$ logarithmic moments cannot all vanish. Thus the order at 1 is at most $|S|$.

For two cuts $a<b$ the pattern is positive, negative, positive, allowing zero throughout any chamber. A witness in the middle alone suffices. With no cuts this gives order zero for a nonnegative kernel with a positive witness. Applying the [general theorem](BSDMellinFiniteSigns.lean) to a particular curve requires proving its sign pattern and identifying its Mellin transform. An upper bound alone does not prove equality in positive rank.
