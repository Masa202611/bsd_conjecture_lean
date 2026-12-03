# Birch and Swinnerton-Dyer research in Lean

**A Lean 4 formalization of algebraic rank zero for the elliptic curve 11a1, with work toward its analytic rank and the Birch and Swinnerton-Dyer conjecture.**

> [!IMPORTANT]
> The general Birch and Swinnerton-Dyer conjecture remains open. This repository records verified results for one curve and the proof obligations that remain. [Clay Mathematics Institute](https://www.claymath.org/millennium/birch-and-swinnerton-dyer-conjecture/)

## 現在の到達点 · Current status

対象はCremonaラベル `11a1`（LMFDB `11.a2`）で表される楕円曲線です。 [曲線データ](https://www.lmfdb.org/EllipticCurve/Q/11/a/2)

$$
E\colon y^2+y=x^3-x^2-10x-20.
$$

| 項目 | 検証状況 |
| --- | --- |
| 有理点群の代数的階数 | **Leanで証明済み**。すべての有理点が2倍になり、有理点群が有限生成で、階数が0になります。 [定理](ElevenA1Rank.lean) · [解説](DESCENT-11A1.md) |
| 解析的階数と中心値 | η積の区間下界、および可積分性の下での積分の正の下界をLeanで証明済み。導手11の新形式と曲線のL関数への接続は形式化中です。 [定理](ElevenA1MellinBound.lean) · [解説](ANALYTIC-11A1.md) |
| 一般のBSD予想 | 任意の楕円曲線での階数一致、Tate–Shafarevich群の有限性、先頭係数公式が研究目標です。 [進捗ログ](PROGRESS.md) |

```mermaid
flowchart LR
    E["楕円曲線 11a1"] --> D["2降下で全有理点が2倍と示す"]
    D --> H["高さの定理から有限生成"]
    H --> R["代数的階数0<br/>Leanで証明済み"]
    E --> Q["虚軸上のη積の下界"]
    Q --> I["積分の正値性<br/>可積分性の下でLeanで証明済み"]
    I -.-> L["曲線のL関数と接続<br/>形式化中"]
```

### 有限体で点を数える

各素数で数えた点の個数を $p+1$ から引いた値が局所トレース $a_p$ です。`11a1` の良い還元で実際に計算した値を図に示します。 [点数と局所多項式のLean証明](ElevenA1Local.lean)

```mermaid
xychart-beta
    title "Local traces for 11a1"
    x-axis "Good prime p" [2, 3, 5, 7]
    y-axis "Trace a_p" -3 --> 2
    bar [-2, -1, 1, -2]
```

| 素数 $p$ | 2 | 3 | 5 | 7 |
| --- | ---: | ---: | ---: | ---: |
| $\#E(\mathbb F_p)$ | 5 | 5 | 5 | 10 |
| $a_p$ | −2 | −1 | 1 | −2 |

## Build and verify

The project pins Lean `v4.37.0-rc1` and the exact public Mathlib fork revision used for the local checks.

```sh
lake update
lake exe cache get
lake build
lake env lean Verify.lean
```

[Verify.lean](Verify.lean) prints the axiom dependencies of the principal theorems. The audited results use only `propext`, `Classical.choice`, and `Quot.sound`.

- [Progress log · 検証と到達基準](PROGRESS.md)
- [Research notes · 文献・異分野の視点・対照実験](RESEARCH.md)
- [Citation](CITATION.cff) and [Apache 2.0 license](LICENSE)

Codex assisted with Lean implementation, verification, and documentation.
