module

public import Curve501029A1Order
public import BSDTail5000
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Transfer five finite inequalities to an order test on the very same form.
The polynomial inequalities and the series identities are explicit hypotheses. -/

@[expose] public section
namespace BSD.Curve501029A1

open Set UpperHalfPlane

structure Margins (P : ℝ → ℝ) : Prop where
  early : ∀ x ∈ Icc 0 (38/100), 1/1000 < P x
  down : ∀ x ∈ Ioo (38/100) (40/100), deriv P x < -(1/1000)
  middle : ∀ x ∈ Icc (40/100) (93/100), P x < -(1/1000)
  up : ∀ x ∈ Ioo (93/100) (95/100), 1/1000 < deriv P x
  late : ∀ x ∈ Icc (95/100) (992/1000), 1/1000 < P x

noncomputable def tail (f : Form) (j : ℕ) : ℝ := ((qExpansion 1 f).coeff (j+5001)).re

structure Series (f : Form) (P Q : ℝ → ℝ) : Prop where
  axis : ∀ t ∈ Ici height, primeAxis f t =
    ((Real.exp (-(2*Real.pi*t)) * Q (Real.exp (-(2*Real.pi*t))) : ℝ) : ℂ)
  cont : ContinuousOn Q (Icc 0 (992/1000))
  value : ∀ x ∈ Icc (0 : ℝ) (992/1000),
    HasSum (fun j : ℕ => tail f j * x^(5000+j)) (Q x - P x)
  slope : ∀ x ∈ Ioo (0 : ℝ) (992/1000),
    HasSum (fun j : ℕ => ((j : ℝ)+5000) * tail f j * x^(4999+j)) (deriv Q x - deriv P x)

theorem axis_of_series {f : Form} {P Q : ℝ → ℝ}
    (hg : ∀ n : ℕ, n ≠ 0 → ‖(qExpansion 1 f).coeff n‖ ≤ (n : ℝ)^2)
    (hs : Series f P Q) (hp : Margins P) : AxisCertificate f := by
  have ht (j : ℕ) : |tail f j| ≤ ((j : ℝ)+5001)^2 := by
    unfold tail
    exact (Complex.abs_re_le_norm _).trans (by simpa using hg (j+5001) (by omega))
  have hv (x : ℝ) (hx : x ∈ Icc (0 : ℝ) (992/1000)) : |Q x - P x| ≤ 1/1000 :=
    tail5000_sum (hs.value x hx) fun j => (tail5000_term hx.1 hx.2 j (ht j)).1
  have hd (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) (992/1000)) : |deriv Q x - deriv P x| ≤ 1/1000 :=
    tail5000_sum (hs.slope x hx) fun j => (tail5000_term hx.1.le hx.2.le j (ht j)).2
  refine ⟨Q, ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    hs.cont, ?_, ?_, ?_, ?_, ?_⟩, hs.axis⟩
  · intro x hx
    linarith [hp.early x hx, (abs_le.mp (hv x ⟨hx.1,hx.2.trans (by norm_num)⟩)).1]
  · refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
      (hs.cont.mono (Icc_subset_Icc (by norm_num) (by norm_num))) ?_
    intro x hx
    rw [interior_Icc] at hx
    have hi : x ∈ Ioo (0 : ℝ) (992/1000) := ⟨lt_trans (by norm_num) hx.1,hx.2.trans (by norm_num)⟩
    linarith [hp.down x hx, (abs_le.mp (hd x hi)).2]
  · intro x hx
    have hi : x ∈ Icc (0 : ℝ) (992/1000) := ⟨le_trans (by norm_num) hx.1,hx.2.trans (by norm_num)⟩
    linarith [hp.middle x hx, (abs_le.mp (hv x hi)).2]
  · refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (hs.cont.mono (Icc_subset_Icc (by norm_num) (by norm_num))) ?_
    intro x hx
    rw [interior_Icc] at hx
    have hi : x ∈ Ioo (0 : ℝ) (992/1000) := ⟨lt_trans (by norm_num) hx.1,hx.2.trans (by norm_num)⟩
    linarith [hp.up x hx, (abs_le.mp (hd x hi)).1]
  · intro x hx
    linarith [hp.late x hx, (abs_le.mp (hv x ⟨le_trans (by norm_num) hx.1,hx.2⟩)).1]

theorem series_reduction (h : ExactLevelData (model ℤ)) :
    ∃ f : Form, GoodHecke 501029 (fun n => (qExpansion 1 f).coeff n) ∧
      TraceAgreement (model ℤ) f ∧
      ∀ P Q : ℝ → ℝ, Series f P Q → Margins P →
        let L := ModularForm.L (by decide : (0 : ℤ) < 2) f
        analyticOrderAt L 1 ≤ 4 ∧
        (analyticOrderAt L 1 = 4 ↔ L 1 = 0 ∧ iteratedDeriv 2 L 1 = 0) := by
  obtain ⟨f, hf, tr, hg, hc⟩ := reduction h
  refine ⟨f, hf, tr, ?_⟩
  intro P Q hs hp
  obtain ⟨_, hu, hz⟩ := hc (axis_of_series hg hs hp)
  refine ⟨hu, ?_⟩
  let L := ModularForm.L (by decide : (0 : ℤ) < 2) f
  have ha : AnalyticAt ℂ L 1 := (CuspForm.differentiable_L _ f).analyticAt 1
  constructor
  · intro h4
    have h' : ((4 : ℕ) : ℕ∞) ≤ analyticOrderAt L 1 := by simpa using h4.ge
    have hj := (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero ha).mp h'
    exact ⟨by simpa using hj 0 (by decide), hj 2 (by decide)⟩
  · rintro ⟨h0,h2⟩
    exact ((hz h0).resolve_right (fun h => h.2 h2)).1

#print axioms axis_of_series
#print axioms series_reduction

end BSD.Curve501029A1
