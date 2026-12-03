# BSD予想のLean形式化に向けた調査

2026年12月1日開始 · 文献調査とLean形式化

[進捗ログと成果の判定基準](PROGRESS.md)で、局所計算から一般証明までの現在地を確認できます。個別曲線 `11a1` については、[有理点群の階数が0であることをLeanで証明](ElevenA1Rank.lean)しました。[代数側の解説](DESCENT-11A1.md)と、[中心値の正値性の紙上の証明](ANALYTIC-11A1.md)も収録しています。

**有理数上の楕円曲線には、独立な有理点がいくつあるか。その答えが、複素関数の零点の深さに現れるというのがBSD予想です。** 解析的階数が0または1なら階数の一致は定理です。一般の場合、特に階数2以上を一律に扱う証明は未解決です。Leanで最初に狙う成果は、既存の定式化を再利用し、個別曲線の代数側と解析側の証拠を別々に検査して結合することです。 [Clay数学研究所](https://www.claymath.org/millennium/birch-and-swinnerton-dyer-conjecture/) · [Andrew Wilesによる公式問題文](https://www.claymath.org/library/monographs/MPPc.pdf#page=48)

最終目標は、任意の楕円曲線 $E/\mathbb Q$ について、階数の一致、テイト＝シャファレヴィッチ群 $\mathrm{Sha}(E/\mathbb Q)$ の有限性、L関数の先頭係数公式をLeanで証明することです。 [全体の到達基準と検証ログ](PROGRESS.md)

## 0. ひとつの曲線を二つの方向から見る

楕円曲線 $E/\mathbb Q$ は、たとえば $y^2=x^3-x$ のような、特異点のない三次曲線です。有理数の座標をもつ点は、無限遠点を単位元とする群 $E(\mathbb Q)$ を作ります。Mordell–Weilの定理によれば、この群は有限生成です。たとえば図書館で同じ経路を繰り返しても独立な経路が増えないように、一つの点を整数倍して別の点を作っても、独立な生成方向の数は増えません。この数が**代数的階数** $r$ です。 [Wilesの公式問題文](https://www.claymath.org/library/monographs/MPPc.pdf#page=48)

別の見方では、素数 $p$ ごとに座標を $p$ で割った余りの世界へ移し、点を数えます。曲線がその世界でも非特異なら **良い還元** と呼びます。良い還元をもつ素数では、点数と基準 $p+1$ の差が、ハッセ–ヴェイユ $L$ 関数を作る材料になります。 [Mathlibの楕円曲線L関数の定義](https://leanprover-community.github.io/mathlib4_docs/Mathlib/AlgebraicGeometry/EllipticCurve/LFunction.html)

```mermaid
flowchart LR
    E["有理数上の楕円曲線 E"] --> Q["有理点の足し算"]
    E --> F["有限体で点を数える"]
    Q --> R["独立な生成方向の数<br/>代数的階数"]
    F --> L["局所因子から L 関数を作る"]
    L --> O["s = 1 で何次まで消えるか<br/>解析的階数"]
    R <-->|"BSD の階数予想"| O
```

| 何を求めるか | 定式化 |
| --- | --- |
| 階数の一致 | $\operatorname{ord}_{s=1} L(E,s)=\operatorname{rank}_{\mathbb Z} E(\mathbb Q)$ |
| 先頭係数と $\mathrm{Sha}$ の有限性 | 階数を $r$ とし、$L^{(r)}(E,1)/r!$ を以下の算術量で表す。 |

$$
\frac{L^{(r)}(E,1)}{r!}
=
\frac{\Omega_E\,\operatorname{Reg}(E)\,|\mathrm{Sha}(E/\mathbb Q)|\,\prod_{p<\infty}c_p}
     {|E(\mathbb Q)_{\mathrm{tors}}|^2}.
$$

$\Omega_E$ は実周期、$\operatorname{Reg}(E)$ は有理点の高さペアリングの行列式、$\mathrm{Sha}$ は局所的には点を持つが大域的な点の存在に障害が残る曲線の情報を集めたTate–Shafarevich群です。$c_p$ は悪い還元での成分に由来するTamagawa数、$\mathrm{tors}$ は有限位数の点を集めた部分群です。式では全実成分を含む周期規約を採り、Tamagawa数の積は有限素数で取ります。 [Wilesの公式問題文](https://www.claymath.org/library/monographs/MPPc.pdf#page=48) · [Jetchev–Skinner–Wanの定式化](https://arxiv.org/abs/1512.06894)

### 素数2で実際に点を数える

Cremonaラベル `11a1` の曲線 $y^2+y=x^3-x^2-10x-20$ では、$\mathbb F_2$ の $(x,y)$ は4組とも式を満たします。無限遠点を加えて5点なので、$a_2=2+1-5=-2$。したがって局所多項式は $1+2T+2T^2$ です。一般に良い素数で、$a_p=p+1-\#E(\mathbb F_p)$ から $1-a_pT+pT^2$ を得ます。$p=11$ はこの曲線の悪い素数で、還元の種類に対応した局所因子を使います。 [11a1の曲線データ](https://www.lmfdb.org/EllipticCurve/Q/11/a/2) · [局所因子と$q$展開](https://www.lmfdb.org/EllipticCurve/Q/11/a/)

| $p$ | $\#E(\mathbb F_p)$ | $a_p$ |
| ---: | ---: | ---: |
| 2 | 5 | −2 |
| 3 | 5 | −1 |
| 5 | 5 | 1 |
| 7 | 10 | −2 |

上の4行は整数演算で再計算し、LMFDBの局所因子と照合しました。有限個の局所値を計算できることと、$s=1$ の近くの挙動を保証できることの間には、級数の一致と解析接続の証明が入ります。

### Leanで検査できる局所計算

[ElevenA1Local.lean](ElevenA1Local.lean) では、MathlibのWeierstrassモデルを使って判別式 $\Delta=-11^5$ を計算します。この整数モデルの判別式が素数 $p$ で消えるのは $p=11$ のときです。斉次式の $z=1$ で有限体の解を数え、$z=0$ の非零解がすべて $(0:1:0)$ を表すことから、無限遠点を一つ加えます。

| 素数 $p$ | 無限遠点を含む点数 | 局所多項式 |
| ---: | ---: | --- |
| 2 | 5 | $1+2T+2T^2$ |
| 3 | 5 | $1+T+3T^2$ |
| 5 | 5 | $1-T+5T^2$ |
| 7 | 10 | $1+2T+7T^2$ |

$p=11$ はこの公式の適用外です。Leanでは追加で、還元した式を点 $(5,5)$ の周りに移すと $(v-5u)(v+5u)-u^3=0$ となり、二つの接線が異なることを示しています。

依存モジュールをビルド済みのMathlibプロジェクトから、`lake env lean <ElevenA1Local.leanのパス>` で証明と依存公理を確認できます。Lean 4.37.0-rc1でコンパイルし、ファイル末尾の `#print axioms` で標準公理の範囲を確認しました。

ここで得るのは有限体の点数から構成した整数係数多項式です。Mathlibの `WeierstrassCurve.localPolynomial` との一致には、$p$ 進体上の最小モデルの還元と、この有限体モデルの点数を結ぶ定理が残ります。中心値 $L(E,1)$ と有理点群の階数は別の証明対象です。 [Mathlibの局所多項式](https://leanprover-community.github.io/mathlib4_docs/Mathlib/AlgebraicGeometry/EllipticCurve/LFunction.html)

## 1. 数学の先行研究と、先に押さえるべき限界

| 分野・手法 | 確立されたこと／文献の主張 | 形式化や一般化で残ること |
| --- | --- | --- |
| モジュラー形式・解析接続 | 有理数上の楕円曲線のモジュラー性により、その $L$ 関数を重さ2のモジュラー形式と結び、解析接続と関数等式を得る。 [Breuil–Conrad–Diamond–Taylor](https://doi.org/10.1090/S0894-0347-01-00370-8) · [Wiles](https://www.claymath.org/library/monographs/MPPc.pdf#page=48) | 代数的階数への接続は別の定理。LeanではEuler因子・Dirichlet級数・解析的な関数の同一性が必要。 |
| Heegner点・高さ・Euler系 | Gross–Zagierが中心導関数をHeegner点の高さと結び、Kolyvaginの手法と合わせて、解析的階数0・1なら階数一致と $\mathrm{Sha}$ の有限性を得る。Euler系とは、異なる体でのコホモロジー類をノルム関係でつないだ族。 [Gross–Zagier](https://doi.org/10.1007/BF01388809) · [Kolyvagin](https://www.mathnet.ru/eng/im1191) · [Wiles](https://www.claymath.org/library/monographs/MPPc.pdf#page=49) | 階数2以上では中心値と一階導関数がともにゼロ。非零な単一点を得る議論から、複数の独立な方向は出てこない。 |
| Iwasawa理論・$p$進解析 | $p$進拡大の塔でSelmer群を制御し、$p$進L関数と結ぶ。Jetchev–Skinner–Wanは、半安定・解析的階数1で、良い還元をもち $E[p]$ が既約な $p\ge5$ の先頭係数公式の $p$ 部分を証明。Burungaleらは超特異素数を含む新たな場合を与える。 [Kato](https://www.numdam.org/article/AST_2004__295__117_0.pdf) · [Skinner–Urban](https://www.math.columbia.edu/~urban/eurp/MC.pdf) · [Jetchev–Skinner–Wan](https://arxiv.org/abs/1512.06894) · [Burungaleら](https://arxiv.org/abs/2409.01350) | $p$部分の等式は、対応する有理数の $p$ 進付値の一致。全素数を覆うには、2や悪い素数などの仮定を個別に確認し、複素側との比較を追う必要がある。 |
| Selmer群からの逆向き | $p^\infty$-Selmer群は有理点と局所条件で切り出したコホモロジーの情報を含む。Burungale–Tianには階数0の $p$-converse の査読論文がある。2026年11月の別プレプリントでは、2等分体がアーベルな曲線で $2^\infty$-Selmer群の有限性から $L(E,1)\ne0$ を導くと報告している。 [Annals掲載論文](https://annals.math.princeton.edu/2026/203-1/p01) · [2026年11月のプレプリント](https://arxiv.org/abs/2611.11566) | $E(\mathbb Q)$ の階数0だけからSelmer群の有限性は出ない。主張の向き、曲線の範囲、$\mathrm{Sha}[p^\infty]$ を制御する仮定を追跡する。 |
| 高階数のEuler・Kolyvagin・Stark系 | 外積と行列式で複数の方向を扱う一般理論がある。Burns–Kurihara–SanoはKatoのゼータ元の導関数について高階数の予想を定式化し、技術的仮定の下で、そのゼータ元の消失次数に関する部分を任意階数で示した。 [Burns–Sakamoto–Sano](https://arxiv.org/abs/1805.08448) · [Burns–Kurihara–Sano](https://www.jstage.jst.go.jp/article/jmath/76/3/76_855/_article/-char/en) | ゼータ元の消失次数と、複素 $L(E,s)$ の消失次数の間に比較が要る。ここを階数一致の既知の結果として使うと循環する。 |
| 関数体・代数幾何 | Ulmerは有限体上の関数体で、階数が大きくなりBSDが成り立つ明示的な族を構成した。楕円曲面の幾何とFrobeniusを通して、階数と零点を同じ対象で比較する発想が見える。 [Ulmer](https://arxiv.org/abs/math/0109163) | 有限体で使えるFrobenius作用と曲面の幾何が前提。$\mathbb Q$ へ移すには対応する対象と比較定理を新たに与える必要がある。 |
| 算術統計・確率モデル | Bhargava–Shankarは不変式論と格子点の数え上げを通じて平均階数を抑えた。Poonen–RainsはSelmer群の分布をランダムな極大等方部分空間の交差でモデル化。曲線の族から希少な事例や検証集合を選ぶのに使える。 [Bhargava–Shankar](https://arxiv.org/abs/1006.1002) · [Poonen–Rains](https://arxiv.org/abs/1009.0287) | 平均値や密度は一曲線ごとの命題を決めない。選んだ族と並べ方を記録し、高階数や悪い還元の事例を意図的に残す。 |

2026年11月には、複素乗法をもつ解析的階数1の有理楕円曲線で先頭係数公式を証明したとするWan–Xiang–Xuのプレプリントも出た。階数0・1で先頭係数にまで迫る動向として追跡する。ここで確認したのは公開原稿とその主張の範囲。 [Wan–Xiang–Xu v1](https://arxiv.org/abs/2611.29641v1)

2026年10月のOpenAIのプレプリントは、二次捻り族で解析的階数0・1がそれぞれ密度 $1/2$ を占めることと、$2^\infty$-Selmer余階数が0・1の場合の逆定理を主張している。11月のBurungale–Tianの原稿は、二次捻りによる変形の考え方を使い、2等分体がアーベルな階数0の場合を扱う。どちらも公開原稿に基づく記述。密度の結果は例外の曲線を分類せず、低余階数の逆定理は高階数の比較を与えない。 [OpenAIの10月7日版原稿](https://raw.githubusercontent.com/openai/math/main/preprints/Goldfelds-analytic-density-conjecture-and-the-2-converse-for-elliptic-curves-October-7-2026/build/main.tex) · [Burungale–Tian v1](https://arxiv.org/abs/2611.11566v1)

**階数2で具体的に足りないもの。** $t=s-1$ と置くと、同じ偶符号の関数等式を満たす $t^2$ と $t^4$ でも、零点次数は違います。実際の完成L関数でも、符号 $+1$ は偶数次、符号 $-1$ は奇数次を許すという制約です。階数2を示すには、たとえば $L(E,1)=L'(E,1)=0$ と $L''(E,1)\ne0$ を揃え、代数側で独立な2方向と階数上限を示す必要があります。代数側の偶奇をSelmer群の偶奇から移す場合は、必要な仮定も確認します。 [Wiles](https://www.claymath.org/library/monographs/MPPc.pdf#page=48) · [Dokchitser–Dokchitser](https://arxiv.org/abs/0906.1815) · [Mathlibの導関数による次数判定](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Analysis/Analytic/Order.html#analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero)

## 2. 人文科学・工学から何を移せるか

| 出発点 | 共通する構造と転用 | 違い／確かめ方 |
| --- | --- | --- |
| 文献学の本文校訂 | TEIの校訂装置では、異なる読みと、それを伝える写本を対応付ける。BSDの実験でも、曲線、素数、観測値、生成手段を記録する。同じ入力に由来する出力をまとめ、どこで読みが分かれるかを比較する。 [TEI Guidelines, Critical Apparatus](https://tei-c.org/release/doc/tei-p5-doc/en/html/TC.html) | 写本の読みは伝承の痕跡。局所因子は数学的に定まるので、同じ予測値を説明する「解釈」ではなく、単独の証拠で到達できる範囲をテストする。 |
| 科学哲学の反例による概念修正 | Lakatosの証明と反駁の方法から、主張に結論が出る最小の反例を先に当てる。Leanでは、解析接続の候補が空のときの全称命題、恒等的に零の関数、無限位数を0に丸めたケースを作り、文の意味を検査する。 [Lakatos, Proofs and Refutations](https://www.cambridge.org/core/books/proofs-and-refutations/authors-introduction/1CE19920411A8AB34725BB01E9C98FF9) | 破れた例が、予想への反例か形式化の定義への反例かを明記する。概念監査には寄与するが、高階数の算術的な橋を与えるには追加の数学が必要。 |
| デジタルアーカイブの来歴管理 | W3C PROV-Oの「どの活動が、どの資料から、何を作ったか」を、証拠の系譜に移す。Sageの出力とLMFDBの表示が同じデータ由来なら、その根を記録する。Leanが検査した証明項と、数表から読み取った値も識別できる。 [W3C PROV-O](https://www.w3.org/TR/prov-o/) · [LMFDBのデータ信頼性](https://www.lmfdb.org/knowledge/show/rcs.rigor.ec.q) | 出所を追えることと数学的に導けることは別の要件。入力モデル・版・出力・検査済み定理を最低限記録すれば、利用範囲を読者が確認できる。 |
| 数値計算・形式手法の証明書 | 算出と検査を分ける。外部で向きを探り、Leanで有理数の区間、打ち切り誤差、モデル一致を検査する。正しい区間が0を含まなければ非零。数体不変量で同型の手法が実装されている。 [Johansson, Arb](https://arxiv.org/abs/1611.02831) · [Certifying rings of integers in number fields](https://arxiv.org/abs/2409.18030) · [LeanCert](https://docs.leancert.io/) | 区間が0を含む場合、精度を上げても厳密な消失は含意されない。消失には関数等式、正確なモジュラー記号計算などを使う。既存の数値評価実装を参照しても、誤差と数学的同一性は別に検査する。 |
| 機械学習による探索 | 楕円曲線のmurmurations研究は、曲線群での素数係数の統計的な振る舞いを示した。学習器は検証対象の発見に使える。Leanの既知補題の探索にはAlphaProofの研究が参考になる。 [Murmurations of elliptic curves](https://arxiv.org/abs/2204.10140) · [AlphaProof論文](https://www.nature.com/articles/s41586-025-09833-y) | 曲線ID、導手帯、同じ捻り族、算術データ由来の特徴量が漏れると精度を過大評価する。族単位で検証集合を分け、発見した候補の証明は別にチェックする。 |

### 実測｜初めの局所因子が同じでも、階数は異なる

同じ二次捻り族から $E_1:y^2=x^3-x$ と $E_{34}:y^2=x^3-1156x$ を選びました。共通の良い素数 $3,5,7,11$ の全座標を曲線ごとに列挙すると、両曲線の $a_p$ は順に $0,-2,0,0$。局所多項式も4個とも同じです。$p=13$ で初めて $+6$ と $-6$ に分かれます。LMFDBでのMordell–Weil階数はそれぞれ0と2です。図の高さは今回再計算した $a_p$、凡例の階数は公開データです。 [LMFDB 32.a3](https://www.lmfdb.org/EllipticCurve/Q/32/a/3) · [LMFDB 18496.j3のデータ](https://www.lmfdb.org/EllipticCurve/Q/data/18496.j3) · [LMFDBの計算法](https://www.lmfdb.org/knowledge/show/rcs.rigor.ec.q)

```mermaid
xychart-beta
    title "Two quadratic twists at the same good primes"
    x-axis "Prime p" [3, 5, 7, 11, 13]
    y-axis "Local trace" -7 --> 7
    line [0, -2, 0, 0, 6]
    line [0, -2, 0, 0, -6]
```

$p=13$ で上に分かれる線は $E_1$、下に分かれる線は $E_{34}$ です。

| 共通の良い素数 $p$ | 3 | 5 | 7 | 11 | 13 |
| --- | ---: | ---: | ---: | ---: | ---: |
| $a_p(E_1)$ | 0 | −2 | 0 | 0 | 6 |
| $a_p(E_{34})$ | 0 | −2 | 0 | 0 | −6 |

グラフに含めていない悪い素数 $2$ でも、両曲線の局所多項式は $1$ です。関数等式の符号も両方 $+1$ です。$E_{34}$ では有限素数の符号が $w_2=-1,\ w_{17}=+1$ で、実素点の $-1$ を掛けると $+1$ を得ます。したがって、**最初の5素数の局所因子と関数等式の符号を合わせても、階数が一意に決まらない**ことがこの組で分かります。一方、$p=13$ では点数がそれぞれ8点と20点になります。計算は Python と Pillow がある環境で `python plot_local_traces.py` と実行すると再現できます。Pillowは描画にのみ使用します。 [LMFDB 32.aの局所因子](https://www.lmfdb.org/EllipticCurve/Q/32/a/) · [32.aの関数等式](https://www.lmfdb.org/L/EllipticCurve/Q/32/a/) · [18496.jの局所因子](https://www.lmfdb.org/EllipticCurve/Q/18496/j/) · [18496.j3の局所符号](https://www.lmfdb.org/EllipticCurve/Q/data/18496.j3) · [Dokchitser–Dokchitser](https://arxiv.org/abs/0906.1815)

> **作業仮説**　同一捻り族で関数等式の符号と局所因子をそろえた対照例を増やすと、次の証明候補が本当に使う情報を狭められる。点数だけ、点数と符号、そこへ2-descentによる上限証明を足した場合を比較する。追加した情報を外すとどの証明義務が成立しなくなるかで判定する。すでに得た1組から、任意の観測範囲で同様の組があるとは結論できない。

## 3. Leanでどこから着手するか

| 入口 | 既存の資産 | 再利用前に確かめること |
| --- | --- | --- |
| 有理点群 | Mathlibの `WeierstrassCurve` と `WeierstrassCurve.Affine.Point` の加法可換群。Stollの `EllipticCurves` はMordell–Weil定理、明示的な2-descent、局所条件などを収録。 [Mathlibの点群](https://leanprover-community.github.io/mathlib4_docs/Mathlib/AlgebraicGeometry/EllipticCurve/Affine/Point.html) · [Stollの実装](https://github.com/MichaelStollBayreuth/EllipticCurves) | 型・曲線モデル・道具の版を揃え、有理点群の階数そのものに結び付ける。有限生成の定理をどのimportで使えるかを確認する。 |
| L関数と消失次数 | Mathlibに `WeierstrassCurve.LFunction`、`WeierstrassCurve.LSeries`、`analyticOrderAt` と導関数による次数判定がある。 [L関数](https://leanprover-community.github.io/mathlib4_docs/Mathlib/AlgebraicGeometry/EllipticCurve/LFunction.html) · [消失次数](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Analysis/Analytic/Order.html) | Dirichlet級数としての定義と解析接続された関数の一致が必要。`W.LSeries 1` をそのまま中心値とする設計は避ける。 |
| BSDの既存定式化 | Lean Millennium Prize Problemsの `ClayBirchSwinnertonDyer` は解析接続の証人と有限階数を要求する。別にMathlibのHasse–Weil級数との比較や精密版の定式化がある。 [LeanDojoの公開コード](https://github.com/lean-dojo/LeanMillenniumPrizeProblems/blob/main/Problems/BirchSwinnertonDyer/Millennium.lean) | 一般命題には証明の穴が残る。同じ定義を書き直す前に、使用するL関数と精密版の各不変量が固定されているかを監査する。 |
| 周辺プロジェクト | LeanBridgeはLMFDBの不変量の定式化と証明書を扱う。ImperialのFLTプロジェクトはモジュラー性持ち上げを含む証明の依存関係を公開。 [LeanBridge Blueprint](https://cbirkbeck.github.io/LeanBridge/) · [ImperialCollegeLondon/FLT](https://github.com/ImperialCollegeLondon/FLT/blob/main/GENERAL.md) | 既存の実装に重複しない境界を探す。FLT向けの主張の仮定を、全有理楕円曲線の解析接続の定理へ無条件に流用しない。 |

解析側では、非特異な曲線に対し、解析接続された関数 $L$ と、収束半平面 $\operatorname{Re}s>3/2$ で元のEuler積に一致することを要求します。必要に応じて完成L関数を使い、$s=1$ の近くで掛け合わせる補完因子が解析的かつ非零であることから、消失次数を移します。`analyticOrderAt` の結果は無限値を持つ `ℕ∞`。有限階数との比較は自然数の埋め込みを使い、無限値を0に落とす変換を避けます。 [LeanDojoの公開コード](https://github.com/lean-dojo/LeanMillenniumPrizeProblems/blob/main/Problems/BirchSwinnertonDyer/Millennium.lean) · [Mathlibの消失次数](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Analysis/Analytic/Order.html)

**ローカル調査の境界。** ワークスペース内にあるMathlibソースで、楕円曲線のL関数、点群の加法可換群、導関数による次数判定を確認した。L関数モジュールのビルド済み成果物は調べたパスに見つからず、上記のL関数APIの記述は資料とソースコードの確認に基づく。

### 実装と検証の優先順

1. **解析と代数で同じ曲線を指定する。** 使用する上流の版を決めて既存定式化を監査し、「$L$ が元の曲線と一致する」「消失次数が有限」「階数が計算対象の有理点群のもの」という三つの証明義務を固定する。恒等的に零の関数、解析接続の証人が空の場合、異なる曲線のデータを混ぜた場合をテストする。
2. **有限体の計算で最初の小さな証明書を作る。** `11a1` で点を数えて局所多項式を再現し、Mathlibの局所因子につなぐ。良い素数2の扱い、無限遠点の欠落、悪い素数11への誤適用を検出する。受入基準は、曲線式から局所因子の等式までLeanで導き、`#print axioms` で `sorryAx` や独自公理が混入していないこと。 [Mathlibの局所因子](https://leanprover-community.github.io/mathlib4_docs/Mathlib/AlgebraicGeometry/EllipticCurve/LFunction.html) · [Leanの証明検証](https://lean-lang.org/doc/reference/latest/ValidatingProofs/)
3. **同じ1曲線で独立な上下限を揃える。** `11a1` の非零中心値は、正確なモジュラー記号による値と周期の比較、または明示的な誤差評価付きの数値計算を候補にする。代数側は曲線に合うdescent（必要に応じて適切な同種写像を利用）で階数上限0を得る。両端の検査にBSDの階数一致を前提として使わない。次に `37.a1` で符号からの中心値の消失と一階導関数の非零、`389.a1` で階数2の試験へ進む。 [Cremonaのモジュラー記号計算](https://johncremona.github.io/book/chapter1.html) · [DokchitserのL値計算](https://arxiv.org/abs/math/0207280) · [LMFDB 37.a](https://www.lmfdb.org/EllipticCurve/Q/37/a/) · [LMFDB 389.a](https://www.lmfdb.org/EllipticCurve/Q/389/a/)
4. **一般の場合で不足する定理を残す。** 個別曲線での検証から、高階数で詰まる箇所が、独立な点の構成、Selmerによる上限、複素と $p$ 進の比較のどれかを特定する。高階数Euler系を一般証明の研究線として追いつつ、有限個の曲線で得た証明と一般定理で必要な仮定を区別する。

```mermaid
flowchart LR
    W["同じ曲線モデル"] --> A["代数側<br/>独立点と階数上限"]
    W --> B["解析側<br/>厳密な消失と非零"]
    A --> P["Leanで両側を検査"]
    B --> P
    P --> C["一曲線の階数一致"]
    C -.-> H["一般化に必要な定理を特定"]
```
