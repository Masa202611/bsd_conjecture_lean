module

public import Curve389A1SplitCentral
import Mathlib.NumberTheory.LSeries.Injectivity
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.CauchyIntegral

/-! A normalized Dirichlet series cannot have a flat analytic continuation at the center. -/

@[expose] public section
namespace BSD

open Filter Complex
open scoped Topology

theorem central_order_positive_finite {a : ℕ → ℂ} (ha : a 1 ≠ 0)
    {A : ℂ → ℂ} (hA : ∀ s : ℂ, 0 < s.re → DifferentiableAt ℂ A s)
    (hS : ∀ s : ℂ, 2 < s.re → LSeriesHasSum a s (A s))
    (hz : A 1 = 0) : 0 < analyticOrderAt A 1 ∧ analyticOrderAt A 1 < ⊤ := by
  let U := {s : ℂ | 0 < s.re}
  have ho : IsOpen U := isOpen_lt continuous_const continuous_re
  have h1 : (1 : ℂ) ∈ U := by simp [U]
  have hd : DifferentiableOn ℂ A U := fun s hs => (hA s hs).differentiableWithinAt
  have han := hd.analyticOnNhd ho
  refine ⟨pos_of_ne_zero ((han 1 h1).analyticOrderAt_ne_zero.mpr hz), lt_top_iff_ne_top.mpr ?_⟩
  intro ht
  have near : A =ᶠ[𝓝 1] 0 := analyticOrderAt_eq_top.mp ht
  have eq : Set.EqOn A 0 U := han.eqOn_of_preconnected_of_eventuallyEq
    (fun _ _ => analyticAt_const) (convex_halfSpace_re_gt 0).isPreconnected h1 near
  have hev : (fun x : ℝ => LSeries a x) =ᶠ[atTop] 0 := by
    filter_upwards [eventually_gt_atTop (2 : ℝ)] with x hx
    exact (hS x hx).LSeries_eq.trans (eq (show (x : ℂ) ∈ U from lt_trans (by norm_num) hx))
  have hab := (hS 3 (by norm_num)).LSeriesSummable.abscissaOfAbsConv_le
  have hfin := hab.trans_lt (EReal.coe_lt_top _)
  exact ha (((LSeries_eventually_eq_zero_iff'.mp hev).resolve_right hfin.ne) 1 one_ne_zero)

namespace Curve389A1

theorem positive_finite_order_of_exact_level (h : ExactLevelData (model ℤ)) :
    ∃ A : ℂ → ℂ, (∀ s : ℂ, 0 < s.re → DifferentiableAt ℂ A s) ∧
      (∀ s : ℂ, 2 < s.re → A s = (model ℚ).LSeries s) ∧
      0 < analyticOrderAt A 1 ∧ analyticOrderAt A 1 < ⊤ := by
  obtain ⟨A,hA,hS,hz⟩ := central_continuation_of_exact_level h
  have h1 : curveCoeff 1 ≠ 0 := by
    simp [curveCoeff, (model ℚ).LFunction_isMultiplicative.map_one]
  exact ⟨A,hA,fun s hs => (hS s hs).LSeries_eq.symm, central_order_positive_finite h1 hA hS hz⟩

end Curve389A1

#print axioms central_order_positive_finite
#print axioms Curve389A1.positive_finite_order_of_exact_level

end BSD
