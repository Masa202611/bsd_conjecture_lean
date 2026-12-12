# What can one more observation prove?

Two candidates can agree on the data and still disagree on the answer.
We test for the first stage where they could differ.

```mermaid
flowchart TD
    A["First possible difference at stage m"] --> B["Series · first nonzero coefficient"]
    A --> C["Arithmetic · first nonzero digit"]
    B --> D["Bound the later terms by a geometric series"]
    C --> E["Prove higher terms vanish in the selected quotient"]
    D --> F["A difference would exceed the observed discrepancy"]
    E --> F
    F --> G["Recover agreement through the target stage"]
```

The [shared lemma](BSDObservationMargin.lean) requires a test at each stage with
strict separation $L>U+B$. Here $L$ bounds the leading signal from below,
$U$ bounds the observed discrepancy from above, and $B$ bounds interference.
If two predictions are each within $\varepsilon$ of one reading, use
$U=2\varepsilon$. Predictions 0 and 2 both fit the reading 1 at tolerance 1.
This explains the strict inequality.

## An analytic limit and a way around it

![Two curves cross at three measured points but separate between the last two.](figures/samples.svg)

Imagine a camera taking three snapshots of an object moving along a track.
The snapshots record its position, but they miss what happens in between.
The green segment shows how far apart the two predictions are at one
unobserved instant. This illustrative plot uses a straight line and the
same line plus $12x^2(x-1/4)(x-1/2)(x-1)$. Both start with slope one.

For any finite sample set $S$, adding $q^2\prod_{s\in S}(q-s)$ preserves
all samples and the linear coefficient. This perturbation need not preserve
modularity. The [one-sample theorem](BSDOneSample.lean) uses extra information.

Let $D(q)=\sum_j d_j q^j$, $0<\rho=|q|<R\le1$, and $|D(q)|\le U$.
Suppose $|d_j|R^j\le C$ for every index and nonzero coefficients through
degree $N$ have magnitude at least $\delta$. Then

$$
\frac{U}{\rho^N}+\frac{C}{R^N}\frac{\rho}{R-\rho}<\delta
\quad\Longrightarrow\quad d_0=\cdots=d_N=0.
$$

For a hypothetical test with $N=11$, $R=1/2$, $\rho=1/16384$, $C=\delta=1$
and $U=\rho^{11}/2$, the left side is $12287/16382$. The small sample
radius forces a correspondingly tiny absolute error. These numbers illustrate
the test and supply no estimate for the actual curve.

For [11a1](ElevenA1OneSample.lean), extension of scalars from the integers
to the complex numbers proves integrality of every formal eta coefficient.
For a weight-two cusp form of level 11 with integral coefficients through
degree 11, the difference therefore has gap at least one in that range.
The theorem recovers its coefficient at 11 as 1 if the stated independent
coefficient bound and sample accuracy hold. Neither bound has been
established here for the form associated with the curve. Matching through
degree 11 alone does not identify arbitrary functions on the upper half-plane.

## An arithmetic limit and a way around it

![Both tests fill a five-by-five grid. On a 25-by-25 grid only test A leaves gaps.](figures/residues.svg)

Read a dot as two numbers, the column and row, starting at zero.
Multiply each number by its own test factor. Color the dot if **both**
answers divide evenly by the grid size. In test A, column 1 gives 5,
which divides evenly by 5 but leaves remainder 5 when divided by 25.
Column 5 gives 25 and passes the finer test. The table counts the filled dots.

| Pair of diagonal entries | Determinant | Kernel size mod 5 | Kernel size mod 25 |
| --- | ---: | ---: | ---: |
| 5, 125 | 625 | 25 | 125 |
| 25, 25 | 625 | 25 | 625 |

For a single coordinate, test $i$ measures $p^{a_i}x$ modulo $p^{k_i}$.
For any integer base $p>1$, all zero tests imply $p^{N+1}\mid x$
exactly when some $k_i\ge a_i+N+1$. Otherwise $0$ and $p^N$ collide,
even with infinitely many tests. See the [precision proof](BSDLocalPrecision.lean).

The [filtered version](BSDObservationSelection.lean) allows a different
test at each stage and an additive error divisible by $p^{a_i+m+1}$ when
$p^m$ divides the input. It uses the same margin lemma with a binary signal.
The selection lemma charges a reused test once and bounds total cost by
the sum of stage budgets. It does not establish optimality.

These are general estimates. Applying them to global classes requires
constructing the relevant arithmetic maps and proving their precision.
No claim about the size of the Tate–Shafarevich group follows from these examples.

[See how a circle explains the level-11 comparison](ETA-BRIDGE.md#why-the-first-coefficient-matters).
Regenerate all seven illustrations with [this script](plot_observation_limits.py).
