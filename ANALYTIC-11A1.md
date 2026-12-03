# 11a1の中心値が正であることをη積から示す

楕円曲線 `11a1` について、$L(E,1)$ は正です。導手11のモジュラー形式が持つ積表示を使うと、丸め誤差のない下界 $L(E,1)\ge(\pi/8)e^{-4\pi}$ を得られます。これは解析側の紙上の証明です。有理点群の階数0は、2降下からLeanで証明しました。 [11a1の曲線モデル](https://www.lmfdb.org/EllipticCurve/Q/11/a/2) · [代数的階数0のLean証明](ElevenA1Rank.lean)

```mermaid
flowchart LR
    F["導手11の新形式 f"] --> Q["虚軸上で q = exp(−2πt)"]
    Q --> B["1 ≤ t ≤ 2 で正の下界"]
    B --> I["Mellin積分が正"]
    I --> L["11a1 の L(E,1) が正"]
```

## 1. 新形式を虚軸で読む

Martin–Onoの積表示に従うと、導手11、重さ2の正規化新形式は $f(z)=\eta(z)^2\eta(11z)^2$ です。導手11の楕円曲線 `11a1` に対応する新形式であり、$L(E,s)=L(f,s)$ が成り立ちます。 [Martin–Onoの定理1](https://uva.theopenscholar.com/files/ken-ono/files/026_8.pdf#page=2) · [新形式11.2.a.aと曲線クラス11.a](https://www.lmfdb.org/ModularForm/GL2/Q/holomorphic/11/2/a/a/)

$t>0$、$q=e^{-2\pi t}$ と置き、$P(q)=\prod_{n\ge1}(1-q^n)$ とします。$\eta$ の二つの先頭因子を二乗して掛けると $q^{2/24}q^{22/24}=q$ なので、

$$
f(it)=qP(q)^2P(q^{11})^2.
$$

$0<q<1$ で $P(q)$ は正です。有限積の各因子の正値性に加え、十分先からの積に長さに依らない下界があるためです。 [実無限積のLean証明](ElevenA1QProduct.lean) · [Mathlibの無限積との一致](ElevenA1TProd.lean)

## 2. 有限区間で積を下から押さえる

$1\le t\le2$ なら、$e^{2\pi t}\ge 1+2\pi t\ge3$ なので、$q\le1/3$。また $q^{11}\le q$ です。有限積の下界を $k=0$ に適用すると、$0\le u\le1/3$ で $P(u)\ge1/2$ が得られます。したがって同じ区間で

$$
f(it)\ \ge\ \frac{q}{16}\ \ge\ \frac{e^{-4\pi}}{16}>0.
$$

Leanでは、周波数を任意の実数 $b>0$ として、複素指数関数による同じ積表示を $q=e^{-bt}$ で実数の式に移します。区間の下界には $b\ge2$ を使います。古典的な積では $b=2\pi$ です。 [複素指数関数と区間下界のLean証明](ElevenA1EtaEuler.lean)

## 3. 中心値に移す

カスプ形式に対するMellin変換は

$$
(2\pi)^{-s}\Gamma(s)L(f,s)
  =\int_0^\infty f(it)t^{s-1}\,dt
$$

を与えます。カスプ条件により両端で積分が収束し、左辺と右辺は解析接続で一致します。$s=1$ では $\Gamma(1)=1$ なので、全域の非負性と長さ1の区間 $[1,2]$ の下界から

$$
L(E,1)
=2\pi\int_0^\infty f(it)\,dt
\ \ge\ \frac{\pi}{8}e^{-4\pi}>0.
$$

従って解析的階数は0です。 [Mathlibのカスプ形式とMellin変換](https://leanprover-community.github.io/mathlib4_docs/Mathlib/NumberTheory/ModularForms/LFunction.html) · [Mathlibのガンマ因子の正規化](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Analysis/SpecialFunctions/Gamma/Deligne.html)

## Leanで残る接続

複素指数関数で書いた積の実部が正の半直線上で可積分なら、区間 $[1,2]$ の下界を積分し、全区間の積分が $e^{-4\pi}/16$ 以上となることをLeanで証明しました。曲線の中心値につなぐには、積をMathlibの `ModularForm.eta` と導手11の新形式に結び付けて可積分性を示し、カスプ幅1の正規化と曲線のL関数との同一性を確認します。 [積分の下界のLean証明](ElevenA1MellinBound.lean) · [Mathlibのカスプ形式とMellin変換](https://leanprover-community.github.io/mathlib4_docs/Mathlib/NumberTheory/ModularForms/LFunction.html#CuspForm.Λ_eq_mellin)
