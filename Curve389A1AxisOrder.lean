module

public import Curve389A1FixedSign
import Mathlib.Tactic.Linarith

/-! One interval certificate suffices for exact order two on the curve side. -/

@[expose] public section
namespace BSD.Curve389A1

open UpperHalfPlane Complex Set MeasureTheory

variable {f : CuspForm level389Group 2} {Q : ℝ → ℝ}

theorem axis_real (hf : LinkedForm f) (hq : AxisCertificate f Q)
    {t : ℝ} (ht : 0 < t) : ((axisValue f t).re : ℂ) = axisValue f t := by
  have hr (u : ℝ) (hu : fixedHeight ≤ u) : ((axisValue f u).re : ℂ) = axisValue f u := by
    rw [hq.series u hu, ofReal_re]
  by_cases h : fixedHeight ≤ t
  · exact hr t h
  have hi : fixedHeight ≤ 1 / (389 * t) := by
    calc
      fixedHeight = 1 / (389 * fixedHeight) := fixedHeight_inv.symm
      _ ≤ _ := one_div_le_one_div_of_le (by positivity)
        (mul_le_mul_of_nonneg_left (le_of_not_ge h) (by norm_num))
  have he := hr _ hi
  have hc := sign_of_fixed_nonzero hf (fixed_nonzero hq)
  have hcast : (389 : ℂ) * (t : ℂ)^2 = ((389*t^2 : ℝ) : ℂ) := by push_cast; rfl
  rw [linked_inversion hf ht, hc, one_mul, hcast, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, ofReal_mul] at he
  exact mul_left_cancel₀ (ofReal_ne_zero.mpr (by positivity)) he

theorem axis_order_bound (hf : LinkedForm f) (hq : AxisCertificate f Q) :
    analyticOrderAt (ModularForm.Λ (by decide : (0 : ℤ) < 2) f) 1 ≤ 2 := by
  let w := fun t => (axisValue f t).re
  have hw : ContinuousOn w (Ioi 0) := by
    unfold w axisValue
    fun_prop
  have hs : ∀ t ∈ Ici (1 / Real.sqrt 389),
      w t = Real.exp (-(2 * Real.pi * t)) * Q (Real.exp (-(2 * Real.pi * t))) := by
    intro t ht
    unfold w
    rw [hq.series t ht, ofReal_re]
  have hinv (t : ℝ) (ht : 0 < t) : w (1 / (389*t)) = (389*t^2)*w t := by
    unfold w
    rw [linked_inversion hf ht, sign_of_fixed_nonzero hf (fixed_nonzero hq), one_mul,
      show (389 : ℂ) * (t : ℂ)^2 = ((389*t^2 : ℝ) : ℂ) by push_cast; rfl, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
  have he : ModularForm.Λ (by decide : (0 : ℤ) < 2) f = mellin (fun t => (w t : ℂ)) := by
    rw [CuspForm.Λ_eq_mellin]
    funext s
    unfold mellin
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    exact congrArg (fun a : ℂ => (t : ℂ) ^ (s - 1) • a) (axis_real hf hq ht).symm
  rw [he]
  exact analyticOrderAt_le_two_of_q_certificate hw hinv hs hq.cont hq.decreasing
    hq.initial hq.negative

theorem curve_order_two_of_axis (hf : LinkedForm f) (hq : AxisCertificate f Q)
    {A : ℂ → ℂ} (hA : CurveContinuation A) (hp : 0 < analyticOrderAt A 1) :
    analyticOrderAt A 1 = 2 := by
  refine (order_two_iff hf hA hp).mpr ⟨sign_of_fixed_nonzero hf (fixed_nonzero hq), ?_⟩
  rw [hf.2.2 A hA 1 (by simp), order_L_eq_completed]
  exact (axis_order_bound hf hq).trans (by norm_num)

/-- The interval input is required only for the particular linked form supplied here. -/
theorem axis_reduction_of_exact_level (h : ExactLevelData (model ℤ)) :
    ∃ (f : CuspForm level389Group 2) (A : ℂ → ℂ), LinkedForm f ∧ CurveContinuation A ∧
      (0 < analyticOrderAt A 1 ∧ analyticOrderAt A 1 < ⊤) ∧
      ((∃ Q, AxisCertificate f Q) → ∀ B, CurveContinuation B → analyticOrderAt B 1 = 2) := by
  obtain ⟨g, A, hg, ha, hp, ht⟩ := linked_form_of_exact_level h
  refine ⟨g, A, hg, ha, ⟨hp, ht⟩, ?_⟩
  rintro ⟨R, hr⟩ B hb
  have he : analyticOrderAt B 1 = analyticOrderAt A 1 :=
    (hg.2.2 B hb 1 (by simp)).trans (hg.2.2 A ha 1 (by simp)).symm
  exact he.trans (curve_order_two_of_axis hg hr ha hp)

#print axioms axis_real
#print axioms axis_order_bound
#print axioms curve_order_two_of_axis
#print axioms axis_reduction_of_exact_level

end BSD.Curve389A1
