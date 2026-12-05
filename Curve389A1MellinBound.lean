module

public import BSDMellinQModel
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The q-series interval needed for the conductor-389 comparison

The Fricke fixed point gives a q-coordinate strictly between one half and
three quarters. A decreasing normalized q-series that is already negative
at two fifths supplies the analytic hypotheses of the order bound.
-/

@[expose] public section

namespace BSD.Curve389A1

open Filter Set
open scoped Topology

theorem fixedPoint_q_bounds :
    (1 / 2 : ℝ) < Real.exp (-(2 * Real.pi / Real.sqrt 389)) ∧
      Real.exp (-(2 * Real.pi / Real.sqrt 389)) < (3 / 4 : ℝ) := by
  have h19 : (19 : ℝ) < Real.sqrt 389 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have h20 : Real.sqrt 389 < (20 : ℝ) := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hSqrt : 0 < Real.sqrt (389 : ℝ) := lt_trans (by norm_num) h19
  let x := 2 * Real.pi / Real.sqrt 389
  have hxLow : (3 / 10 : ℝ) < x := (lt_div_iff₀ hSqrt).mpr (by
    linarith [Real.pi_gt_three, h20])
  have hxHigh : x < (1 / 2 : ℝ) := (div_lt_iff₀ hSqrt).mpr (by
    linarith [Real.pi_lt_four, h19])
  have hExpLow : (4 / 3 : ℝ) < Real.exp x := calc
    _ < 1 + (3 / 10 : ℝ) + (3 / 10 : ℝ) ^ 2 / 2 := by norm_num
    _ ≤ Real.exp (3 / 10) := Real.quadratic_le_exp_of_nonneg (by norm_num)
    _ ≤ Real.exp x := Real.exp_le_exp.mpr hxLow.le
  have hExpHigh : Real.exp x < 2 := calc
    _ ≤ Real.exp (1 / 2) := Real.exp_le_exp.mpr hxHigh.le
    _ < 2 := by
      have h := Real.exp_bound_div_one_sub_of_interval' (x := 1 / 2) (by norm_num) (by norm_num)
      norm_num at h ⊢
      exact h
  change (1 / 2 : ℝ) < Real.exp (-x) ∧ Real.exp (-x) < (3 / 4 : ℝ)
  rw [Real.exp_neg, ← one_div]
  exact ⟨(lt_div_iff₀ (Real.exp_pos x)).mpr (by linarith),
    (div_lt_iff₀ (Real.exp_pos x)).mpr (by linarith)⟩

/-- Remaining inputs are the actual newform series, its Fricke identity,
and the certified sign and monotonicity of its q-series quotient. -/
theorem analyticOrderAt_le_two_of_q_certificate {w Q : ℝ → ℝ}
    (hCont : ContinuousOn w (Ioi 0))
    (hFricke : ∀ t : ℝ, 0 < t → w (1 / (389 * t)) = (389 * t ^ 2) * w t)
    (hSeries : ∀ t ∈ Ici (1 / Real.sqrt 389),
      w t = Real.exp (-(2 * Real.pi * t)) * Q (Real.exp (-(2 * Real.pi * t))))
    (hQCont : ContinuousOn Q (Icc 0 (3 / 4)))
    (hQDeriv : ∀ q ∈ Ioo 0 (3 / 4), deriv Q q < 0)
    (hQ₀ : 0 < Q 0) (hQneg : Q (2 / 5) < 0) :
    analyticOrderAt (mellin (fun t => (w t : ℂ))) 1 ≤ 2 := by
  have hSqrt : 0 < Real.sqrt (389 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  let c : ℝ := 1 / Real.sqrt 389
  have hc : 0 < c := one_div_pos.mpr hSqrt
  have hFixed : 1 / (389 * c) = c := by
    apply (div_eq_iff (mul_pos (by norm_num) hc).ne').2
    dsimp [c]
    field_simp [hSqrt.ne']
    nlinarith [Real.sq_sqrt (show 0 ≤ (389 : ℝ) by norm_num)]
  let q₀ := Real.exp (-(2 * Real.pi * c))
  have hq₀ : (1 / 2 : ℝ) < q₀ ∧ q₀ < (3 / 4 : ℝ) := by
    dsimp [q₀, c]
    rw [mul_one_div]
    exact fixedPoint_q_bounds
  have hQAnti : StrictAntiOn Q (Icc 0 (3 / 4)) :=
    strictAntiOn_of_deriv_neg (convex_Icc _ _) hQCont fun q hq =>
      hQDeriv q (by simpa only [interior_Icc] using hq)
  have hSubset : Icc 0 q₀ ⊆ Icc 0 (3 / 4) := fun _ hx => ⟨hx.1, hx.2.trans hq₀.2.le⟩
  have hsign : Q q₀ < 0 := by
    have hqMem : q₀ ∈ Icc 0 (3 / 4) := ⟨(lt_trans (by norm_num) hq₀.1).le, hq₀.2.le⟩
    have hTest : (2 / 5 : ℝ) ∈ Icc 0 (3 / 4) := by norm_num
    exact (hQAnti hTest hqMem (lt_trans (by norm_num) hq₀.1)).trans hQneg
  exact analyticOrderAt_mellin_one_le_two_of_decreasing_q_model (by norm_num)
    (mul_pos (by norm_num) Real.pi_pos) hc hFixed hCont hFricke hSeries
    (hQCont.mono hSubset) (fun _ hx _ hy hxy => hQAnti (hSubset hx) (hSubset hy) hxy) hQ₀ hsign

/-- Given the upper bound, an even central reflection and exact central
vanishing suffice for analytic order two. -/
theorem analyticOrderAt_eq_two_of_even_center_zero {F : ℂ → ℂ}
    (hF : AnalyticAt ℂ F 1) (hEven : (fun s => F (2 - s)) =ᶠ[𝓝 1] F)
    (hZero : F 1 = 0) (hUpper : analyticOrderAt F 1 ≤ 2) :
    analyticOrderAt F 1 = 2 := by
  have hNotOne : ¬ analyticOrderAt F 1 ≤ 1 := by
    intro h
    have hOrd := analyticOrderAt_eq_of_reflection_and_bounds (r := 0) hF
      (by simpa using hEven) (by simp) (by simpa using h)
    exact (hF.analyticOrderAt_eq_zero.mp (by simpa using hOrd)) hZero
  refine le_antisymm hUpper ?_
  rw [show (2 : ℕ∞) = 1 + 1 by norm_num, ENat.add_one_le_iff (by simp)]
  exact lt_of_not_ge hNotOne

#print axioms fixedPoint_q_bounds
#print axioms analyticOrderAt_le_two_of_q_certificate
#print axioms analyticOrderAt_eq_two_of_even_center_zero

end BSD.Curve389A1
