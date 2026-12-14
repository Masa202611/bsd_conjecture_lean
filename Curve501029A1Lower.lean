module

public import BSDScaleDifference
public import BSDLogMomentOrder
public import Curve501029A1Series
import Mathlib.Tactic.NormNum

/-! Lower and upper bounds on one and the same L-function. No
decomposition of the actual level-501029 kernel is assumed globally. -/

@[expose] public section
namespace BSD

open UpperHalfPlane Complex Set MeasureTheory

namespace Scale

/-- Equality is required only on the positive axis. -/
def Representation {Γ : Subgroup (GL (Fin 2) ℝ)} {k : ℤ}
    (f : CuspForm Γ k) (r : ℕ) : Prop :=
  ∃ (u v : ℝ) (g h : ℝ → ℂ), u ≠ 0 ∧ v ≠ 0 ∧
    (∀ s, MellinConvergent g s) ∧ (∀ s, MellinConvergent h s) ∧
    AnalyticAt ℂ (mellin g) 1 ∧ AnalyticAt ℂ (mellin h) 1 ∧
    ∀ t : ℝ, 0 < t → f (ofComplex (I * t)) = (diff u)^[r] g t + (diff v)^[r] h t

theorem order_lower {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic] {k : ℤ}
    (hk : 0 < k) {f : CuspForm Γ k} {r : ℕ} (h : Representation f r) :
    (r : ℕ∞) ≤ analyticOrderAt (ModularForm.L hk f) 1 := by
  obtain ⟨u,v,g,h,hu,hv,hg,hh,ag,ah,he⟩ := h
  have e : ModularForm.Λ hk f = mellin
      (fun t => (diff u)^[r] g t + (diff v)^[r] h t) := by
    rw [CuspForm.Λ_eq_mellin]
    funext s
    unfold mellin
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    exact congrArg (fun a : ℂ => (t : ℂ) ^ (s - 1) • a) (he t ht)
  rw [order_L_eq_completed, e]
  exact two_scale_lower hu hv hg hh ag ah r

end Scale

namespace Curve501029A1

local notation "hk" => (by decide : (0 : ℤ) < 2)

/-- The upper-bound data already include enough parity information
to reduce the lower bound to two explicit integrals. -/
theorem lower_tests {f : Form} (hu : analyticOrderAt (ModularForm.L hk f) 1 ≤ 4)
    (hz : ModularForm.L hk f 1 = 0 →
      (analyticOrderAt (ModularForm.L hk f) 1 = 4 ∧ iteratedDeriv 2 (ModularForm.L hk f) 1 = 0) ∨
      (analyticOrderAt (ModularForm.L hk f) 1 = 2 ∧ iteratedDeriv 2 (ModularForm.L hk f) 1 ≠ 0)) :
    (analyticOrderAt (ModularForm.L hk f) 1 = 4 ↔
      axisMoment f 0 = 0 ∧ axisMoment f 2 = 0) ∧
    (Scale.Representation f 4 → analyticOrderAt (ModularForm.L hk f) 1 = 4) := by
  refine ⟨⟨?_, ?_⟩, fun h => le_antisymm hu (by simpa using Scale.order_lower hk h)⟩
  · intro h
    have ha := (order_ge_iff_moments hk f 4).mp (by simpa using h.ge)
    exact ⟨ha 0 (by decide), ha 2 (by decide)⟩
  · rintro ⟨ha,hb⟩
    have hp := (order_ge_iff_moments hk f 1).mpr (by
      intro i hi
      obtain rfl : i = 0 := by omega
      exact ha)
    have h0 := ((CuspForm.differentiable_L hk f).analyticAt 1).analyticOrderAt_ne_zero.mp
      (ne_of_gt (lt_of_lt_of_le (by norm_num) hp))
    refine ((hz h0).resolve_right ?_).1
    rintro ⟨he,_⟩
    rw [order_L_eq_completed] at he
    have h2 : analyticOrderAt (ModularForm.Λ hk f) 1 = ((2 : ℕ) : ℕ∞) := by simpa using he
    exact ((analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero
      ((CuspForm.differentiable_Λ hk f).analyticAt 1)).mp h2).2
      ((completed_derivative hk f 2).trans hb)

theorem combined_tests (h : ExactLevelData (model ℤ)) :
    ∃ f : Form, GoodHecke 501029 (fun n => (qExpansion 1 f).coeff n) ∧
      TraceAgreement (model ℤ) f ∧
      ∀ P Q : ℝ → ℝ, Series f P Q → Margins P →
        let L := ModularForm.L hk f
        analyticOrderAt L 1 ≤ 4 ∧
        (analyticOrderAt L 1 = 4 ↔ axisMoment f 0 = 0 ∧ axisMoment f 2 = 0) ∧
        (Scale.Representation f 4 → analyticOrderAt L 1 = 4) := by
  obtain ⟨f,hf,ht,hg,hc⟩ := reduction h
  refine ⟨f,hf,ht,?_⟩
  intro P Q hs hp
  obtain ⟨_,hu,hz⟩ := hc (axis_of_series hg hs hp)
  exact ⟨hu, lower_tests hu hz⟩

end Curve501029A1

#print axioms Scale.order_lower
#print axioms Curve501029A1.lower_tests
#print axioms Curve501029A1.combined_tests

end BSD
