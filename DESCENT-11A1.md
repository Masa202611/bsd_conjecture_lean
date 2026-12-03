# 11a1の有理点群の階数を2-descentで求める

楕円曲線 $E:y^2+y=x^3-x^2-10x-20$ の有理点群の階数が0であることをLeanで証明しました。平方類と素数2での条件から2倍写像の全射性を導き、高さの定理を適用します。Fisherの降下計算も、導手11の曲線の階数が0であることを別の方法で与えます。 [階数0のLean証明](ElevenA1Rank.lean) · [曲線の同定](https://www.lmfdb.org/EllipticCurve/Q/11/a/2) · [Fisherの論文](https://doi.org/10.1112/S0024611502013977)

```mermaid
flowchart LR
    P["有理点 P"] --> C["平方類 x(P) − α"]
    C --> I["全素点で付値が偶数"]
    I --> U["大域の候補は 1 と 1−θ"]
    U --> Q["素数2で 1−θ を除く"]
    Q --> Z["E(ℚ)/2E(ℚ) が自明"]
    Z --> R["階数 0"]
```

## 1. 三次体を選ぶ

$Y=y+1/2$ と置くと $Y^2=f(x)$ となり、$f(X)=X^3-X^2-10X-79/4$ です。$h(T)=T^3-2T^2+2$ の根を $\theta$ として $K=\mathbb Q(\theta)$ と置きます。$h$ は2でEisensteinの判定法を満たします。有理根があると既約分数の分子と分母がともに偶数になり、矛盾します。三次式の可約性は有理根を伴うため、$[K:\mathbb Q]=3$ です。 [Eisensteinの判定と有理根の排除のLean証明](ElevenA1DescentPolynomial.lean)

$$
\alpha=2\theta^2-\frac72\theta,\qquad
\theta=\frac{192+2\alpha-16\alpha^2}{121}.
$$

これらの式は $h(\theta)=0$ と $f(\alpha)=0$ を相互に移します。特に $\mathbb Q(\alpha)=K$ なので、$f$ が $\alpha$ の最小多項式です。二つの式の往復と三次式の判別式は、[Leanファイル](ElevenA1Descent.lean)で確認できます。

$h$ の判別式は $-44$。したがって $K$ の符号数は $(1,1)$ で、$\mathbb Z[\theta]$ の整数環における指数が1か2です。指数2なら体の判別式は $-11$ になります。符号数 $(1,1)$ の三次体に対してMinkowskiの定理が与えるイデアル類の代表のノルムの上界は $8\sqrt{|D_K|}/(9\pi)$。$|D_K|=11$ ならこの上界は1未満で、正整数のノルムを持つ代表が存在することと矛盾します。よって $\mathcal O_K=\mathbb Z[\theta]$、$D_K=-44$ です。$|D_K|=44$ なら同じ上界が2未満なので、すべてのイデアル類にノルム1の代表があり、類数は1です。二つの不等式には $\pi>3$ と $\sqrt{11}<27/8$、$\sqrt{44}<27/4$ を使えます。 [Minkowskiの上界と整数環の判別式](https://www.jmilne.org/math/CourseNotes/ANT.pdf)

### 指数2を除く有限計算

指数が2なら、$\mathcal O_K/\mathbb Z[\theta]$ の非自明な元は $(a+b\theta+c\theta^2)/2$ で表せます。$a,b,c$ はそれぞれ0か1で、すべて0の場合を除きます。$\theta^3=2\theta^2-2$ を使い、基底 $(1,\theta,\theta^2)$ での乗法行列の行列式を取ると、候補のノルムは次のとおりです。

| $(a,b,c)$ | ノルム |
| --- | ---: |
| $(0,0,1)$ | $1/2$ |
| $(0,1,0),(0,1,1)$ | $-1/4$ |
| $(1,0,0),(1,1,0)$ | $1/8$ |
| $(1,0,1)$ | $17/8$ |
| $(1,1,1)$ | $19/8$ |

代数的整数のノルムは整数なので、どの候補も整数環に入りません。これでも指数1が従います。

### Leanでの整数環の証明

代数的整数 $z=a+b\theta+c\theta^2$ に対して、$z,z\theta,z\theta^2$ のトレースを取ります。3本の一次式を解くと $22a,22b,22c$ が整数になります。$11z$ に上の分母2の検査を適用し、続いて $z$ に分母11の検査を適用します。法11のトレース条件は分子の剰余を $(4t,3t,t)$ に制限します。その代表を11で割った元のノルムは $2t^3/11$ なので、ノルムが整数なら $11\mid t$ です。これで残る分母も消え、$\mathcal O_K=\mathbb Z[\theta]$ が従います。 [整数環のLean証明](ElevenA1IntegerRing.lean) · [有限の分母検査](ElevenA1OrderResidues.lean)

```mermaid
flowchart LR
    A["代数的整数 z"] --> B["三つのトレース<br/>22z の座標は整数"]
    B --> C["分母2の検査<br/>11z の座標は整数"]
    C --> D["分母11の検査<br/>z の座標は整数"]
```

### ノルムによる割り算で類数1を導く

整数座標を引いて、任意の元の座標を各軸の区間 $[-1/2,1/2]$ に入れます。この立方体を各軸16分割すると4,096個の箱になります。箱ごとに整数ベクトルによる平行移動を選び、箱の全点でノルムの絶対値が1未満となることを、端点だけを使った区間演算で検査しました。座標の端点を32倍して整数にすると、ノルムは同次三次式なので $32^3$ 倍になります。Leanは全箱で1未満となる平行移動の存在と、区間演算の評価が箱の全点で成り立つことを検査します。Pythonで別に再計算した一様上界は $4095/4096$ です。 [全箱のLean検査](ElevenA1NormCover.lean) · [区間評価のLean証明](ElevenA1NormCoverSound.lean) · [Pythonによる全箱の再計算](check_order_norm_cover.py)

この近似を $x/d$ に適用すると、整数環の元 $q$ を選べて $|N(x-dq)|<|N(d)|$ になります。非零イデアルの中で正の絶対ノルムが最小の元 $d$ を取れば、どの $x$ に対しても余り $x-dq$ は0です。したがってイデアルは $(d)$ に等しくなり、イデアル類群の位数は1です。 [ノルム近似のLean証明](ElevenA1NormApproximation.lean) · [主イデアル環と類数1のLean証明](ElevenA1PrincipalIdeals.lean)

平行移動の効果は立方体の角で確認できます。座標 $(-1/2,-1/2,-1/2)$ のノルムは $-19/8$ ですが、最後の座標に1を足した $(-1/2,-1/2,1/2)$ では $1/8$ です。別ファイルから定理を読み込み、両方の値と類数1を再検査しました。

## 2. 平方類を単数まで絞る

標準の2-descentでは、$P\ne O$ を $\delta(P)=[x(P)-\alpha]$ に、$O$ を自明な平方類に送ります。これは $E(\mathbb Q)/2E(\mathbb Q)$ から $K^\times/K^{\times2}$ への単射です。同じ写像を $\mathbb Q_p$ 上でも使えます。$f$ は既約なので、有理点で $x(P)=\alpha$ となる場合はありません。また $N_{K/\mathbb Q}(x(P)-\alpha)=f(x(P))=Y(P)^2$ です。 [Cohenの2-descent写像、第8.3.1節](https://swc-math.github.io/aws/2006/06CohenExtract.pdf#page=149)

ノルムは $x-\alpha$ を掛ける線形写像の行列式です。$\theta^3=2\theta^2-2$ を使って各列を基底 $(1,\theta,\theta^2)$ で表すと、掛け算と平方完成のつながりが明示できます。 [行列とその行列式のLean証明](ElevenA1DescentNorm.lean)

$$
\det\begin{pmatrix}x&4&1\\7/2&x&4\\-2&-1/2&x-1\end{pmatrix}
=x^3-x^2-10x-\frac{79}{4}=\left(y+\frac12\right)^2.
$$

### 平方類が自明なら点を二等分できる

アフィン点 $P$ で $x(P)-\alpha=z^2$ とします。$N(z)^2=Y(P)^2$ なので、$z$ の符号を必要に応じて変え、$N(z)=-Y(P)$ とします。$N(T+z)$ と $N(T-z)$ を掛けると $-f(x(P)-T^2)$ になります。$N(T+z)=T^3+s_1T^2+s_2T-Y(P)$ と書くと、$T^4$ と $T^2$ の係数を比べることで、平方完成した座標での半分の点 $Q=(x(P)+s_2,-Y(P)-s_1s_2)$ が得られます。Leanでは、この点が曲線上にあり、その接線を使った加法で $Q+Q=P$ になるところまで検査しました。 [ノルム多項式](TwoDescentNormCertificate.lean) · [点を二等分するLean証明](RationalTwoDescentHalving.lean)

```mermaid
flowchart LR
    A["x(P) − α = z²"] --> B["N(T+z) と N(T−z) の積"]
    B --> C["T⁴ と T² の係数から Q を求める"]
    C --> D["Q + Q = P"]
    D -->|降下写像は加法を保つ| A
```

この図の逆向きは、$Q+Q$ の平方類が $[x(Q)-\alpha]^2=1$ になることを使います。無限遠点は単位元に対応します。これで核が $2E(\mathbb Q)$ と一致し、点群を二倍点で割った商からの単射が得られます。 [11a1の降下写像と単射のLean証明](ElevenA1DescentInjective.lean)

具体例として、$P=(16,-61)$ では $z=-1-4\theta+3\theta^2/2$ が $z^2=16-\alpha$ を満たします。点の加法でも、接線の傾き5から $(5,5)+(5,5)=(16,-61)$ と出ます。別ファイルから定理を読み込み、平方根の式と実際の点の加法の両方をLeanで検査しました。

### 奇素数

$p$ が奇素数なら $\alpha$ は $p$ の上のすべての素点で整です。$x(P)$ の $p$ 進付値が負なら、元のWeierstrass方程式で最低付値を比べると $2v_p(y)=3v_p(x)$。したがって $v_p(x)$ は偶数で、$v_{\mathfrak p}(x-\alpha)$ も偶数です。

$x(P)$ が $p$ で整なら、$x-\alpha$ を割る素イデアルでは $\overline\alpha=\overline x\in\mathbb F_p$ です。$p\ne11$ では逆変換の分母121が可逆なので、$\overline\theta$ がその $\overline x$ で一意に決まり $\mathbb F_p$ に属します。整数環が $\mathbb Z[\theta]$ であることから、この条件を満たす素イデアルは高々一つで、剰余次数は1です。

$p=11$ では $h(T)\equiv (T-3)(T-5)^2\pmod{11}$。根3と5での $\overline\alpha$ はそれぞれ2と5なので、ここでも $x-\alpha$ を割る素イデアルは高々一つで、剰余次数は1です。いずれの場合も、ノルムが平方であることからその素イデアルでの付値は偶数です。

### 分母を払って剰余を調べる

Leanでは有理点の座標を $x=A/d^2$、$y=B/d^3$ と書き、$\gcd(A,d)=1$ を使います。方程式の両辺の分母は、それぞれ $\operatorname{den}(y)^2$ と $\operatorname{den}(x)^3$ です。分母を払った分子を元の分母で割った剰余は先頭項の分子の冪なので、約分は起きません。平方と立方の指数が互いに素であるため、共通の整数 $d$ が得られます。 [座標の分母のLean証明](ElevenA1RationalDenominators.lean)

整数環の基底 $(1,\theta,\theta^2)$ では、2倍した根 $b=2\alpha=4\theta^2-7\theta$ を使えます。$\theta$ を復元する式は分母を払うと $121\theta=192+b-4b^2$ です。この式は任意の標数で成り立ち、標数11では二つの根での $b$ が4と10に分かれます。このため、剰余体が同じときに $b$ の値から $\theta$ の値が一意に決まることをLeanで証明できました。 [任意の剰余体に通用する根の復元](ElevenA1ResidueRoots.lean)

分母を払った元を $\gamma=2d^2(x-\alpha)=2A+7d^2\theta-4d^2\theta^2$ とすると、ノルムは $2(2B+d^3)^2$ です。奇標数で $\gamma$ が消えるときに $d$ も消えれば、$2A$ が消えるので $A$ も消えます。これは $\gcd(A,d)=1$ に反します。したがってこの剰余体では $b=2A/d^2$ が決まり、上の根の復元が使えます。 [整数の分子とそのノルム](ElevenA1DescentNumerator.lean) · [分母が消えないことの証明](ElevenA1ResidueRoots.lean)

この復元で $\theta$ は素体に入り、整数環が $\mathbb Z[\theta]$ だから剰余体全体も素体に一致します。標数2では $h(\theta)$ が $\theta^3$ に還元されるため、$\theta$ の剰余は0です。したがって、どの素数 $p$ の上でも $\gamma$ を割る素イデアルは高々一つで、存在すればその絶対ノルムは $p$ です。Leanではこの一意性とノルムの値を形式化しました。 [剰余体のLean証明](ElevenA1PrimeResidue.lean) · [素イデアルと絶対ノルムのLean証明](ElevenA1PrimeIdealSupport.lean)

Leanで、$\gamma$ の既約因子の指数が、その因子の絶対ノルム $p$ における $v_p(2(2B+d^3)^2)$ に等しいことを証明しました。同じ絶対ノルムを持つ既約因子が単数倍を除いて一つに決まるため、ノルムの積を取っても、どの因子の指数か読み戻せます。奇素数 $p$ では因子2が寄与せず、平方の寄与は偶数です。 [既約因子の指数と偶奇](ElevenA1FactorParity.lean)

### 素数2

Leanでは、$\theta^3=2(\theta-1)(\theta+1)$ と、$\theta-1$ と $\theta+1$ の明示的な逆元から $(2)=(\theta)^3$ を証明しました。$\theta$ は絶対ノルム2の素元です。$\gamma$ での指数は $1+2v_2(2B+d^3)$ なので、$\theta$ を1個掛けると全指数が偶数になります。したがって $\theta\gamma=uw^2$ となる整数環の単数 $u$ と元 $w$ が存在します。別の単数 $v$ を $2v=\theta^3$ と置き、分母を戻すと $x-\alpha=vu\bigl(w/(\theta^2d)\bigr)^2$ になります。ここまでを任意のアフィン有理点に対してLeanで確認しました。 [2の主イデアル](ElevenA1RamificationAtTwo.lean) · [分母を戻すLean証明](ElevenA1SquareNumerator.lean)

$E$ は2で良い還元を持ち、$\#E(\mathbb F_2)=5$ です。還元写像は全射で、位数5の群では2倍写像が全単射です。任意の $P\in E(\mathbb Q_2)$ は、局所の2-descentで、無限遠点に還元される点 $P-2Q$ に置き換えられます。置き換えた点が $O$ なら平方類は自明です。それ以外では $x$ の付値は負の偶数 $-2m$ です。$\delta$ に掛ける平方 $2^{2m}$ を選べば、

$$
2^{2m}(x-\alpha)
  = 2^{2m}x-2^{2m}\left(2\theta^2-\frac72\theta\right)
  \equiv 1\pmod{2}
$$

となります。第一項は奇数の2進単数で、第二項は $m\ge1$ により2の倍数です。よって局所の平方類は $1\bmod 2$ の単数で表せ、2の上でも付値は偶数です。 [良い還元の還元写像](https://websites.umich.edu/asnowden/teaching/2013/679/L08.html) · [良い還元と点数のLean証明](ElevenA1Local.lean)

## 3. 残った非自明な単数を除く

前節により、$\delta(P)$ は整数環の単数の平方類で表せます。$N(x-\alpha)=(y+1/2)^2$ は正なので、単数のノルムは $+1$ です。ここまでをLeanで証明しました。以下では、その平方類が自明になることを紙上で示します。 [単数のノルムのLean証明](ElevenA1SquareNumerator.lean)

Dirichletの単数定理により、単数の平方類の群は位数4です。実埋め込みがあるため1の冪根は $\pm1$ で、$N(-1)=-1$。したがってノルムが正の平方類は二つです。単数 $\beta=1-\theta$ は $N(\beta)=h(1)=1$。しかも

$$
\mathcal O_K/(2)\ \cong\ \mathbb F_2[T]/(T^3)
$$

で、任意の平方は $T$ の項を持たないため $1-T$ は平方になりません。よってノルムが正の二つの候補は $1$ と $\beta$ です。 [Dirichletの単数定理](https://www.jmilne.org/math/CourseNotes/ANT.pdf) · [平方にならないことのLean証明](ElevenA1Descent.lean)

2の上の素点は一つです。その完備化の整数環を2で割った環も $\mathbb F_2[T]/(T^3)$ です。もし $\beta$ が局所で $1\bmod 2$ の単数と同じ平方類に属すれば、両者を結ぶ平方の根は単数で、還元すると $1-T$ が平方になります。従って $\beta$ は局所像から除かれ、$\delta(P)=1$ です。

以上により $E(\mathbb Q)/2E(\mathbb Q)$ は自明です。Mordell–Weilの有限生成定理を適用すると自由部分の階数は0です。

### Leanで検証した整数環での還元

Leanでは $\mathcal O_K/(\theta^2)$ で直接判定します。この剰余環では $2=0$、$\theta\ne0$、$\theta^2=0$ です。整数環の元は基底 $(1,\theta,\theta^2)$ で書けるため、平方の剰余は $0$ か $1$ に限られます。したがって $\beta=1-\theta$ はこの剰余環で平方になりません。 [剰余環での平方判定](ElevenA1UnitReduction.lean)

| $d$ の偶奇 | 掛ける平方 | 得られる整数環の元 $q$ | $q$ の剰余 |
| --- | --- | --- | --- |
| $d=2k$ | $d^2$ | $A-8k^2\theta^2+14k^2\theta$ | $A\equiv1$。$\gcd(A,d)=1$ により $A$ は奇数 |
| $d$ が奇数 | $(\theta d)^2$ | $A\theta^2-2d^2\theta^4+7d^2(\theta^2-1)$ | $-7d^2\equiv1$ |

$x-\alpha=uw^2$ にこの平方を掛けると、$q=u(sw)^2$ です。$u$ は単数なので $(sw)^2$ が整となり、$sw$ も整です。よって $q$ の剰余が $1$ なら、$sw$ の平方の剰余も $1$ で、$u$ 自身の剰余が $1$ です。これを任意のアフィン有理点に対してLeanで証明しました。 [分母の偶奇と単数の還元](ElevenA1UnitReduction.lean)

ノルム1の単数群が単数 $e$ の整数冪で生成されると仮定します。$N(1-\theta)=1$ であり、その剰余は自明でないので、生成元 $e$ の剰余も自明でありません。単数の剰余は二乗すると $1$ になるため、$e^n$ が剰余 $1$ を持つなら $n$ は偶数です。この議論と既存の降下写像の核の定理をLeanでつなぎ、巡回性の仮定の下で、無限遠点を含むすべての有理点が別の有理点の2倍になることを証明しました。 [単数の平方判定と有理点の2倍](ElevenA1UnitReduction.lean) · [降下写像の核](ElevenA1DescentInjective.lean)

### Dirichletの単数定理で巡回性を証明

三次多項式の実根は高々一つです。三次体では実埋め込みの個数と複素埋め込みの対の数が $r_1+2r_2=3$ を満たすので、符号数は $(1,1)$ です。Dirichletの定理から単数は一つの生成元の整数冪とねじれの積で書けます。奇数次の数体ではねじれは $\pm 1$ で、$N(-1)=-1$ です。任意の単数を自身のノルム符号で割る準同型を使うと、ノルム1の単数にはその生成元の符号を補正した一つの生成元が得られます。この巡回性をLeanで証明し、上の仮定を外して、すべての有理点が2倍であることを確認しました。 [実埋め込みのLean証明](ElevenA1RealRoot.lean) · [単数群と2倍写像のLean証明](ElevenA1UnitGroup.lean) · [MathlibのDirichletの単数定理](https://leanprover-community.github.io/mathlib4_docs/Mathlib/NumberTheory/NumberField/Units/DirichletTheorem.html#NumberField.Units.exist_unique_eq_mul_prod)

## 4. 有理点群の階数が0であることをLeanで証明

すべての有理点が2倍なので、$E(\mathbb Q)/2E(\mathbb Q)$ は自明であり、特に有限です。点の座標の大きさを測る高さには、一定の高さ以下の点が有限個しかないNorthcott性と、加法に対する近似平行四辺形則があります。これらをMathlibの高さによる降下定理に渡すと、$E(\mathbb Q)$ が有限生成だと分かります。 [楕円曲線の高さと近似平行四辺形則](https://leanprover-community.github.io/mathlib4_docs/Mathlib/NumberTheory/Height/EllipticCurve.html) · [有限生成のLean証明](ElevenA1Rank.lean)

ねじれ部分群で割った群は自由アーベル群で、2倍写像は商でも全射です。もし基底ベクトルがあれば、その基底に沿う座標 $1$ が整数の2倍になるはずです。これに矛盾するため、自由部分の階数は0です。Leanの最終定理は `BSD.ElevenA1.rationalPoints_finrank_eq_zero` です。 [階数0のLean証明](ElevenA1Rank.lean)
