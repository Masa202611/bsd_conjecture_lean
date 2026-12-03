# BSD予想の進捗と成果の判定基準

2026年12月1日開始 · 対象は有理数上の楕円曲線

$L(E,s)$ が $s=1$ で消える次数と、有理点群 $E(\mathbb Q)$ の独立な生成方向の数が一致するかを追います。Leanで検査した範囲と、数学として新しい範囲を記録します。 [Clay数学研究所の公式問題文](https://www.claymath.org/library/monographs/MPPc.pdf#page=48)

```mermaid
flowchart TD
    A["到達済み<br/>11a1 の有限体点数と局所多項式"]
    G["解析側で到達済み<br/>複素指数関数の積と区間下界"]
    J["代数側で到達済み<br/>11a1 の階数0を Lean で証明"]
    B["個別曲線の BSD 階数一致<br/>解析側・代数側を独立に証明"]
    C["既知の階数 0・1 の定理<br/>対象全体を Lean で形式化"]
    D["新しい定理の候補<br/>既知の範囲を超える階数 2 以上の曲線族"]
    E["一般の階数一致<br/>有理数上のすべての楕円曲線"]
    F["精密 BSD<br/>先頭係数公式と Tate–Shafarevich 群の有限性"]
    A --> G
    A --> J
    G --> B
    J --> B
    B -.-> C
    B -.-> D
    C -.-> E
    D -.-> E
    E -.-> F
    classDef done fill:#e2f3e8,color:#143c29,stroke:#408760
    class A,G,J done
```

実線は今回の作業順、破線はその先の研究方向を示します。たとえば、個別曲線をいくつ検査しても、対象すべてに通用する定理には新たな議論が必要です。

| チェックポイント | 到達を判定する証拠 | 研究上の位置づけ |
| --- | --- | --- |
| **1. 局所計算** | `11a1` の曲線式で良い還元を確認し、有限体上の点数から素数2・3・5・7の局所多項式を導く。Leanで依存公理を検査する。 | **到達済み。** 既知の算術データを再現する形式化。 [Lean証明](ElevenA1Local.lean) |
| **2. 個別曲線の階数一致** | 同一の `11a1` について、曲線のL関数との同一性と $L(E,1)\ne0$、有理点群の階数0を、それぞれ証明する。 | **代数側はLeanで到達。** 解析側は紙上で導出済み。Leanではカスプ形式とMellin積分、曲線のL関数との同一性の接続が残る。 [代数的階数0のLean証明](ElevenA1Rank.lean) |
| **3. 解析的階数0・1の既知定理** | すべての対象曲線について、$\operatorname{ord}_{s=1}L(E,s)=0$ または $1$ なら有理点群の階数が一致することを、必要な定理ごとLeanで検査する。解析接続・点群・階数の定義を追跡できる。 | 大規模な形式数学の成果になり得る。数学上の主張は既知。 [Wilesの公式問題文](https://www.claymath.org/library/monographs/MPPc.pdf#page=49) |
| **4. 高階数で新しい範囲を開く** | 明示した曲線族や条件の下で、階数2以上の独立な大域点や上限と、複素L関数の高階消失や非零を結ぶ新定理を示す。既知の定理から得られる範囲と文献で照合し、対象・例外・仮定を明記する。 | **新しい数学的成果の候補。** 新規性は主張と対象を確定した時点で判定する。 [高階数の研究例](https://www.jstage.jst.go.jp/article/jmath/76/3/76_855/_article/-char/en) |
| **5. 一般の階数予想** | 任意の $E/\mathbb Q$ で、曲線に対応する解析接続と有限の階数を用意し、両者を結ぶ。元の予想に相当する仮定や定義の空虚さがないことを第三者が確認できる形にする。 | 一般の場合は未解決。達成すれば数学上の大きな成果。 [Clayの現況](https://www.claymath.org/millennium/birch-and-swinnerton-dyer-conjecture/) · [Leanの既存定式化](https://github.com/lean-dojo/LeanMillenniumPrizeProblems/blob/main/Problems/BirchSwinnertonDyer/Millennium.lean) |
| **6. 精密BSD** | $\mathrm{Sha}$ の有限性と先頭係数公式を示す。同じ曲線・不変微分の正規化で周期、高さの行列式、Tamagawa数、ねじれ点を比較する。 | 階数の一致に加えて、先頭係数が持つ算術情報まで説明する結果。 [公式問題文](https://www.claymath.org/library/monographs/MPPc.pdf#page=48) · [先頭係数公式の部分結果](https://arxiv.org/abs/1512.06894) |

## 検証ログ

### 2026-12-01 · 文献調査と対照実験

階数0と2の二次捻り曲線が、最初の5素数の局所因子と関数等式の符号では区別できないことを確認した。良い素数の点数は全座標の列挙と二次指標の和で照合した。階数と悪い素数の局所情報はLMFDBに基づく。この対照例は、有限の局所情報だけを根拠に階数を推定する方法の検査に使える。 [実験、グラフ、根拠](README.md)

### 2026-12-01 · 11a1の局所計算を形式化

$\Delta=-11^5$、無限遠点の代表 $(0:1:0)$、素数2・3・5・7の点数 $(5,5,5,10)$ と局所多項式を証明した。素数のうち、この整数モデルの判別式が消えるのは11だけである。素数11では、還元した式の特異点の二つの接線が異なることも検査した。

Lean 4.37.0-rc1でコンパイル。監査した定理が使う公理は `propext`、`Classical.choice`、`Quot.sound` の範囲。チェックポイント2へ進むには、解析接続されたL関数の中心値と有理点群の階数を独立に証明する必要がある。 [Lean証明](ElevenA1Local.lean)

### 解析側の進展 · 実 $q$ 積の極限が正であることを証明

有限積の各項が正でも、その極限は0になり得ます。今回は $0\le q<1$ で、最初の $k$ 個を除いた任意の長さ $N$ の積に対して、次の下界を証明しました。

$$
(1-q)\prod_{j=1}^{N}(1-q^{k+j})\ \ge\ 1-q-q^{k+1}.
$$

$q^{k+1}\le (1-q)/2$ となる $k$ を選ぶと、残りの積は長さにかかわらず $1/2$ 以上です。たとえば $q=1/2$ なら $k=1$ で、先頭の因子 $1/2$ と合わせて極限の下界は $1/4$ です。先頭からの有限積の極限を $P(q)$ とします。Leanではこの極限への収束と、任意の有限集合の積を使っても下限が一致することも確認しました。この結果から $0<q<1$ で $qP(q)^2P(q^{11})^2>0$ が従います。 [Lean証明](ElevenA1QProduct.lean)

Lean 4.37.0-rc1でコンパイルし、主要な5定理の依存公理を監査しました。別ファイルから証明を読み込み、$q=1/2$ での下界と $q=99/100$ での正値性を確認しました。

### 解析側の進展 · Mathlibの無限積と一致

有限集合で取る積の収束から、$P(q)$ とMathlibの実無限積 `tprod` が等しいことをLeanで証明しました。導手11の二つの積に対して、連続な環準同型で移した先でも積の値と式全体が一致することを証明しました。 [Lean証明](ElevenA1TProd.lean)

### 代数側の進展 · 11a1の階数0を紙上で導出

$t^3-2t^2+2$ の三次体で整数環と類数を求めると、2-descentで残る大域的な平方類の候補は $1$ と $1-t$ です。素数2での良い還元と点数5を使うと、局所像は $1\bmod 2$ の単数で表せます。$1-t$ はこの条件を満たせないため、$E(\mathbb Q)/2E(\mathbb Q)$ が自明になり、階数0が従います。

Leanでは、Mathlibの2ねじれ多項式と三次式の根の対応、判別式 $-44$、および特性2で $1-X$ が $X^3$ を法とする平方にならないことを検査しました。整数環と類数、局所還元、降下写像そのものを曲線に結ぶLean証明が残ります。 [階数0の紙上の証明と図解](DESCENT-11A1.md) · [Lean証明](ElevenA1Descent.lean)

無限積と2-descentの両モジュールをLean 4.37.0-rc1でコンパイルし、計7定理の依存公理が標準公理の範囲であることを確認しました。別ファイルで両モジュールを読み込み、無限積の正値性、導手11の積の等式、判別式、平方の障害を使う例を検査しました。

### 代数側の進展 · 降下に使う三次式の根を検査

$h(T)=T^3-2T^2+2$ が $\mathbb Z[T]$ で既約であることを、素数2におけるEisensteinの判定法で形式化しました。有理根を既約分数 $a/b$ として仮定すると、$a^3-2a^2b+2b^3=0$ から $a$ と $b$ がともに偶数となることも独立に証明しました。三次式なので、これで $\mathbb Q[T]$ での既約性が従います。根の座標変換から元の2ねじれ多項式にも有理根がなく、アフィン有理点で $(y+1/2)^2$ が0にならないことを確認しました。 [三次式と非零性のLean証明](ElevenA1DescentPolynomial.lean)

```mermaid
flowchart LR
    A["仮の有理根 a/b<br/>a と b は互いに素"] --> B["分母を払う<br/>a³ − 2a²b + 2b³ = 0"]
    B --> C["a が偶数"]
    C --> D["代入すると b も偶数"]
    D --> E["矛盾<br/>有理根は存在しない"]
```

### 代数側の進展 · 座標を平方ノルムに結ぶ

既約な $h$ の根 $\theta$ を添加した数体 $K=\mathbb Q(\theta)$ をLeanで構成し、基底 $(1,\theta,\theta^2)$ と $[K:\mathbb Q]=3$ を証明しました。$\alpha=2\theta^2-(7/2)\theta$ とおくと、$x-\alpha$ を掛ける線形写像の行列式は $x^3-x^2-10x-79/4$ です。$x-\alpha$ が0にならず、そのノルムが曲線上で $(y+1/2)^2$ に等しいことを検査しました。降下で使う $1-\theta$ の逆元 $\theta^2-\theta-1$ も検査しました。 [三次体と平方ノルムのLean証明](ElevenA1DescentField.lean) · [乗法行列のLean証明](ElevenA1DescentNorm.lean)

三次式、数体、ノルムの3モジュールをLean 4.37.0-rc1でコンパイルしました。監査した15定理には標準公理 `propext`、`Classical.choice`、`Quot.sound` が使われています。法11で $h$ の根が3と5に限られ、$\alpha$ の値がそれぞれ2と5になることも列挙で検査しました。 [法11での検査](ElevenA1DescentPolynomial.lean)

別モジュールから具体的な数体の定義と定理を読み込み、次元3と、曲線上の $(5,5)$ と $(16,60)$ でのノルム $121/4$ と $14641/4$ を再検査しました。 [降下の全体図](DESCENT-11A1.md)

### 2026-12-02 · 2-descent写像の単射性を形式化

平方類では、比が平方になる元を同一視します。Leanでは、有理点 $P$ から得る平方類 $[x(P)-\alpha]$ が点の加法を平方類の乗法に移すことを、割線と接線の交点多項式から証明しました。逆に $x(P)-\alpha=z^2$ と仮定し、二つの三次ノルム多項式を掛けた等式から有理点 $Q$ を復元して $Q+Q=P$ を証明しました。この二方向から、11a1に対する次の単射が得られます。 [準同型の一般証明](RationalTwoDescentHom.lean) · [核の一般証明](RationalTwoDescentKernel.lean) · [11a1への適用](ElevenA1DescentInjective.lean)

$$
E(\mathbb Q)/2E(\mathbb Q)\ \hookrightarrow\ K^\times/K^{\times 2}.
$$

非有理な2ねじれ根 $\alpha$ を含む三次体で、$N(t-\alpha)$ が平方完成した曲線の三次式と一致すれば、同じ議論を他の有理数上の楕円曲線にも適用できます。この段階では9つのLeanモジュールをコンパイルし、23定理の依存がLeanの標準公理の範囲にあることを確認しました。 [ノルムから多項式を得るLean証明](TwoDescentNormCertificate.lean) · [降下の図解](DESCENT-11A1.md)

### 2026-12-02 · 三次体の整数環を形式化

降下に使う $K=\mathbb Q(\theta)$ の代数的整数は、ちょうど整数係数の $a+b\theta+c\theta^2$ になることを証明しました。トレースから座標の分母を22の約数に限定し、2と11をノルムで取り除きます。2では非零の7候補、11ではトレースが許す方向 $(4,3,1)$ だけを検査すれば十分です。 [整数環のLean証明](ElevenA1IntegerRing.lean) · [分母を除く図解](DESCENT-11A1.md)

### 2026-12-02 · 類数1をノルム近似から形式化

立方体を4,096箱に分割し、各箱を整数座標だけずらすと、箱に含まれるすべての有理点でノルムの絶対値が1未満になることをLeanで証明しました。任意の非零イデアルで絶対ノルムが最小の元を取ると、これがイデアルを生成し、類数1が従います。Pythonの整数演算でも全箱を再検査し、選んだ移動での一様上界は $4095/4096$ でした。整数環と類数の7モジュールをコンパイルし、17定理の依存公理を監査しました。これで各素点での付値が偶数と示せれば、降下の像を単数の平方類まで絞れます。 [類数1のLean証明](ElevenA1PrincipalIdeals.lean) · [ノルム近似のLean証明](ElevenA1NormApproximation.lean) · [Pythonでの再計算](check_order_norm_cover.py)

### 2026-12-03 · 降下の分子が消える剰余を特定

有理点の座標を $x=A/d^2$、$y=B/d^3$ と書き、$\gcd(A,d)=1$ となることを証明しました。整数環の元 $\gamma=2d^2(x-\alpha)$ のノルムは $2(2B+d^3)^2$ です。同じ標数 $p$ の二つの体への還元で $\gamma$ が消えるなら、それらの核は等しくなります。さらに、還元が全射なら像は $\mathbb F_p$ と同型です。これを非零の素イデアルの商に適用し、$\gamma$ を割る素イデアルは各 $p$ の上で高々一つ、存在すれば絶対ノルムは $p$ になることを証明しました。 [分母のLean証明](ElevenA1RationalDenominators.lean) · [整数の分子とノルム](ElevenA1DescentNumerator.lean) · [剰余体と核の証明](ElevenA1PrimeResidue.lean) · [素イデアルの一意性とノルム](ElevenA1PrimeIdealSupport.lean)

```mermaid
flowchart LR
    P["有理点 (A/d², B/d³)"] --> G["整数環の元 γ"]
    G --> R["γ が消える剰余体"]
    R --> T["θ の剰余は素体内で一意"]
    T --> K["同じ標数で消える元は同じ"]
```

別ファイルから分母の定理を読み込み、負の有理数と分母30の有理数で再検査しました。曲線の点 $(5,5)$ では $N(\gamma)=242=2\cdot11^2$ で、標数11の根では $4\theta^2-7\theta=10$ に対応するのは $\theta=5$ だけです。両方をLeanで確認しました。 [例と導出](DESCENT-11A1.md)

さらに $\gamma$ の既約因子が生成する主イデアルの絶対ノルムは素数であり、同じ絶対ノルムを持つ既約因子どうしは単数倍であることを確認しました。今回の7モジュールで22定理の依存公理を監査しました。 [既約因子のLean証明](ElevenA1PrimeFactorNorm.lean)

### 2026-12-03 · ノルムから素因子の指数を読み取る

整数環の元 $\gamma=2d^2(x-\alpha)$ を割る各既約因子の指数を、その絶対ノルム $p$ における $2(2B+d^3)^2$ の素因数分解から読めることをLeanで証明しました。奇素数 $p$ の指数はすべて偶数です。2については、整数環での主イデアルの等式 $(2)=(\theta)^3$ を検証しました。 [ノルムと指数](ElevenA1FactorParity.lean) · [2の主イデアル](ElevenA1RamificationAtTwo.lean)

```mermaid
flowchart LR
    G["分母を払った元 γ"] --> N["絶対ノルム 2(2B+d³)²"]
    N --> P["奇素数の指数はすべて偶数"]
    T["θ−1 と θ+1 の逆元"] --> R["2 の主イデアルは θ の主イデアルの3乗"]
```

### 2026-12-03 · Mathlibに再利用できる平方判定を抽出

一意分解モノイドで、非零の元の素因子の指数がすべて偶数なら、単数倍を除いて平方になることを形式化しました。Mathlibの既存定理が与える平方因子のない残りを調べ、素因子が残ると指数が奇数になることから示します。 [一般補題](FactorParitySquare.lean)

### 2026-12-03 · 11a1の降下の像を単数まで絞る

$\theta$ の絶対ノルムは2で、$\theta$ は素元です。分子 $\gamma$ の $\theta$ における指数は奇数なので、$\theta$ を1個掛ければ全指数が偶数になります。上の一般補題を使い、分母を戻して、任意のアフィン有理点で $x-\alpha$ が整数環の単数と数体内の平方の積になることをLeanで証明しました。この単数のノルムは1です。4モジュールの13定理で、依存公理が `propext`、`Classical.choice`、`Quot.sound` の範囲にあることを確認しました。 [単数と平方への分解](ElevenA1SquareNumerator.lean)

```mermaid
flowchart LR
    A["θ を1個掛ける"] --> B["θγ の全指数が偶数"]
    B --> C["θγ は単数 × 整数環の平方"]
    C --> D["分母を戻して x − α はノルム1の単数 × 数体の平方"]
    D -.-> E["残る単数の平方類を判定"]
```

### 2026-12-03 · 11a1の単数を小さな剰余環で判定

任意のアフィン有理点で、$x-\alpha$ に適切な平方を掛けると、整数環の元となり、$\theta^2$ を法とする剰余は $1$ になります。分母が偶数なら $d^2$、奇数なら $(\theta d)^2$ を掛けます。この剰余環で平方は $0$ または $1$ に限られ、単数 $1-\theta$ は平方になりません。降下の元に現れるノルム1の単数の剰余が $1$ になることもLeanで証明しました。 [剰余環と単数のLean証明](ElevenA1UnitReduction.lean) · [分母の偶奇ごとの計算](DESCENT-11A1.md)

```mermaid
flowchart LR
    A["分母 d の偶奇に合わせて平方を掛ける"] --> B["整数環で θ² を法として 1"]
    B --> C["降下の元に現れる単数も剰余 1"]
    T["比較に使う単数 1−θ の剰余は平方にならない"] --> D["単数の平方類を判定"]
    C --> D
    H["残る条件<br/>ノルム1の単数群が巡回"] -.-> D
    D --> E["すべての有理点が別の有理点の2倍"]
```

巡回性を仮定すると、単数の剰余が $1$ であることから生成元の指数が偶数と分かります。これを既存の降下写像の核の定理に接続し、条件付きで $E(\mathbb Q)/2E(\mathbb Q)$ が自明になることをLeanで証明しました。単数と実埋め込みの2モジュールで11定理の依存公理を監査し、Leanの標準公理の範囲内であることを確認しました。 [条件付きで2倍写像の全射性を示すLean証明](ElevenA1UnitReduction.lean)

三次多項式の実根は高々一つです。非負では $h(t)=(t-4/3)^2(t+2/3)+22/27>0$、負の範囲では $h$ が狭義増加になることから示します。Leanでこれを三次体から順序体への埋め込みの一意性につなぎました。Dirichletの単数定理を適用するための実埋め込みの上限です。 [実根と実埋め込みのLean証明](ElevenA1RealRoot.lean) · [Dirichletの単数定理](https://leanprover-community.github.io/mathlib4_docs/Mathlib/NumberTheory/NumberField/Units/DirichletTheorem.html)

有理点群の有限生成には Michael Stoll の公開Lean実装を利用できる見込みです。宣言 `WeierstrassCurve.Affine.fg_point_of_numberField` は同じ点型を対象とし、Leanの版は `4.37.0-rc1` で一致します。Mathlibの固定コミットは異なるため、こちらの証明と同じ環境でのコンパイルは未検証です。 [有限生成のLean実装](https://github.com/MichaelStollBayreuth/EllipticCurves/blob/main/EllipticCurves/MordellWeil.lean) · [依存版](https://github.com/MichaelStollBayreuth/EllipticCurves/blob/main/lake-manifest.json)

### 2026-12-03 · 単数定理と高さの依存関係を取得

Lean `4.37.0-rc1` の作業環境で、Dirichletの単数定理、楕円曲線と数体の高さ、および階数に必要なモジュールの公式キャッシュを取得・展開しました。展開数は推移的依存関係を含めて3,633件です。有理点がすべて2倍であることを示せば、Mathlibの高さの近似平行四辺形則とNorthcott性から、この曲線の有理点群の有限生成を直接導けます。 [Mathlib公式キャッシュ](https://github.com/leanprover-community/mathlib4/blob/master/Cache/README.md) · [高さの定理](https://leanprover-community.github.io/mathlib4_docs/Mathlib/NumberTheory/Height/EllipticCurve.html#WeierstrassCurve.Affine.approx_parallelogram_law)

### 2026-12-03 · 11a1のすべての有理点が2倍であることを形式化

三次体の符号数 $(1,1)$ をLeanで確定し、Dirichletの単数定理を適用しました。単数のノルムは $\pm1$ です。単数を自身のノルム符号で割る準同型で、すべてのノルム1の単数が一つの単数の整数冪になることを示しました。これで前のチェックポイントの巡回性の仮定が外れ、すべての有理点が2倍であることが従います。 [巡回性と2倍写像のLean証明](ElevenA1UnitGroup.lean)

```mermaid
flowchart LR
    A["三次体の符号数は (1, 1)"] --> B["単数の自由部分の階数は1"]
    B --> C["ノルム1の単数群は巡回"]
    C --> D["2降下の像が自明"]
    D --> E["11a1 の全有理点が2倍"]
```

### 2026-12-03 · 11a1の代数的階数0をLeanで証明

すべての有理点が2倍なので、$E(\mathbb Q)/2E(\mathbb Q)$ は自明です。Mathlibの高さの近似平行四辺形則とNorthcott性を高さによる降下定理に適用し、有理点群の有限生成を証明しました。ねじれで割った自由部分でも2倍が全射であるため、各基底ベクトルの座標 $1$ が整数の2倍になるという矛盾から階数0が従います。単数群と階数の2モジュールで4定理の依存公理を監査し、`propext`、`Classical.choice`、`Quot.sound` の範囲にあることを確認しました。別ファイルから2倍写像の全射性、有限生成、階数0の3定理を呼び出す検証も通過しました。 [有限生成と階数0のLean証明](ElevenA1Rank.lean) · [代数側の解説](DESCENT-11A1.md)

```mermaid
flowchart LR
    A["有理点はすべて2倍"] --> B["2倍で割った商が自明"]
    B --> C["高さの定理から有理点群は有限生成"]
    C --> D["ねじれを除いた自由部分でも2倍は全射"]
    D --> E["基底の座標1は整数の2倍にならない"]
    E --> F["代数的階数は0"]
```

### 解析側の進展 · 複素指数関数の積に正の区間下界

周波数を $b>0$ とする複素指数関数の積を置き、虚軸 $z=it$ で、複素数への実数の標準埋め込みを通じて $qP(q)^2P(q^{11})^2$ に一致することをLeanで証明しました。$q=e^{-bt}$ です。$b\ge2$ と $1\le t\le2$ から $q\le1/3$ が従い、積の実部は $e^{-2b}/16$ 以上になります。紙上では $b=2\pi$ としてMellin変換に適用すると $L(E,1)\ge(\pi/8)e^{-4\pi}>0$ が従います。Leanでは `ModularForm.eta`、導手11の新形式、Mellin積分、曲線のL関数の接続が残ります。 [複素指数関数と区間下界のLean証明](ElevenA1EtaEuler.lean) · [解析側の紙上の証明と図解](ANALYTIC-11A1.md)

正の半直線上での可積分性を仮定すると、積の実部の積分が $e^{-2b}/16$ 以上になることをLeanで証明しました。$[1,2]$ は長さ1で、区間の外でも積の実部は非負です。今後は導手11の新形式に結び付けて可積分性とL関数との同一性を示します。この補題の依存公理はLeanの標準公理の範囲内です。 [Mellin積分の下界のLean証明](ElevenA1MellinBound.lean)

### 精密版に使う補題 · 各素数での等式を有理数の等式に戻す

Mathlibの `padicValRat` を使い、正の有理数 $A,B$ の $p$ 進付値がすべての素数で一致すれば $A=B$ であることをLeanで証明しました。$A/B$ の分子と分母が同じ素因数分解を持つことを示します。精密BSDでは、階数 $r$ と $\mathrm{Sha}$ の有限性を確立した上で、次の二つを比較する段階に使えます。

$$
A=\frac{L^{(r)}(E,1)}{r!\,\Omega_E\,\operatorname{Reg}(E)},\qquad
B=\frac{|\mathrm{Sha}(E/\mathbb Q)|\,\prod_{p<\infty}c_p}
        {|E(\mathbb Q)_{\mathrm{tors}}|^2}.
$$

一般の場合には左の値の有理性と正値性、全素数での付値の一致も証明義務です。 [全素数の付値を集めるLean証明](RefinedBSDValuations.lean)

この二つのモジュールはLean 4.37.0-rc1でコンパイルしました。監査した6定理は標準公理を使用し、別ファイルから虚軸上の正値性と区間下界、付値からの復元、符号と0の例を検査しました。

## 11a1の階数0を既知の数学からどう導くか

- **解析側。** 導手11の新形式は $f(z)=\eta(z)^2\eta(11z)^2$。$z=it$、$t>0$ では $q=e^{-2\pi t}$ が0と1の間にあり、すべての積の因子が正です。$\sum_{n\ge1}q^n$ と $\sum_{n\ge1}q^{11n}$ が収束するため、極限の積も正です。カスプ形式に対するMellin変換の収束と曲線のL関数との一致を使えば、$L(E,1)=2\pi\int_0^\infty f(it)\,dt>0$ が従います。MathlibにはDedekindの $\eta$ 関数の非零性とカスプ形式のMellin変換があるので、導手11での同一性と積分の正値性を形式化の対象にできます。 [Martin–OnoのTheorem 1](https://uva.theopenscholar.com/files/ken-ono/files/026_8.pdf#page=2) · [LMFDBの新形式と曲線の対応](https://www.lmfdb.org/ModularForm/GL2/Q/holomorphic/11/2/a/a/) · [Mathlibのカスプ形式のL関数](https://leanprover-community.github.io/mathlib4_docs/Mathlib/NumberTheory/ModularForms/LFunction.html)
- **代数側。** 素数2での直接の2-descentを使います。既知の結果との照合には、導手11の曲線について5等分体上ですでにMordell–Weil階数が0であることを示したFisherの結果も使えます。 [直接の2-descent](DESCENT-11A1.md) · [Fisherの論文](https://doi.org/10.1112/S0024611502013977)

チェックポイント2の残りは、既にLeanで示した代数的階数0と、同じ曲線の $L(E,1)>0$ を結び付けることです。 [代数的階数0のLean証明](ElevenA1Rank.lean) · [解析側の解説](ANALYTIC-11A1.md)

## 一般のBSD予想に向けた未証明の接続

- **高階数の解析と算術を結ぶ。** Burns–Kurihara–Sanoの定理1.14は、還元タイプを限定せずに古典的BSD公式の $p$ 部分へ接続します。適用には階数一致、$\mathrm{Sha}$ の有限性、Iwasawa主予想、一般化Perrin–Riou予想、Bockstein regulatorの非零が必要です。この定理を使う研究線では、階数一致と $\mathrm{Sha}$ の有限性を別に証明してから先頭係数の比較に使います。 [Burns–Kurihara–Sanoの定理1.14](https://kurihara.math.keio.ac.jp/bks4.pdf#page=8)
- **精密版の不変量を実際の曲線に固定する。** LeanDojoの `ClayBirchSwinnertonDyer` は有限階数と非零のTaylor先頭項を求める階数予想です。同じファイルの精密版には自由に選べるデータについての注意が付きます。精密版の目標では $\mathrm{Sha}$ を大域から各完備化へのコホモロジー写像の核とし、周期、regulator、Tamagawa数、ねじれ群の位数を同じ曲線から算出した量として固定します。 [LeanDojoの階数の定義](https://github.com/lean-dojo/LeanMillenniumPrizeProblems/blob/main/Problems/BirchSwinnertonDyer/Millennium.lean#L872) · [精密版の注意](https://github.com/lean-dojo/LeanMillenniumPrizeProblems/blob/main/Problems/BirchSwinnertonDyer/Millennium.lean#L1514) · [Wilesの公式問題文](https://www.claymath.org/library/monographs/MPPc.pdf#page=48)

## 新しい成果を記録するときの基準

主張ごとに、定理を適用する対象と仮定、最も近い既知の定理、独立に検査できる成果物を添えます。Leanで宣言が通った場合も、その宣言が意図した数学を表すかを読み、`#print axioms` で依存公理を確認します。公開版の図には、証明できた範囲と未検証の範囲を表示します。 [Leanの証明検証](https://lean-lang.org/doc/reference/latest/ValidatingProofs/)
