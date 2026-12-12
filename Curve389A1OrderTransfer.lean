module

public import BSDSplitOrder
public import BSDCentralOrder
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.CauchyIntegral

/-! The split correction preserves the zero divisor of the modular L-function.
The multiplicities are independent of the choice of analytic continuation. -/

@[expose] public section
namespace BSD

open Filter Complex UpperHalfPlane
open scoped Topology

theorem continuation_order_unique {A B : ℂ → ℂ}
    (hA : ∀ s : ℂ, 0 < s.re → DifferentiableAt ℂ A s)
    (hB : ∀ s : ℂ, 0 < s.re → DifferentiableAt ℂ B s)
    (he : ∀ s : ℂ, 2 < s.re → A s = B s)
    (s : ℂ) (hs : 0 < s.re) :
    analyticOrderAt A s = analyticOrderAt B s := by
  let U := {z : ℂ | 0 < z.re}
  have ho : IsOpen U := isOpen_lt continuous_const continuous_re
  have h1 : DifferentiableOn ℂ A U := fun z hz => (hA z hz).differentiableWithinAt
  have h2 : DifferentiableOn ℂ B U := fun z hz => (hB z hz).differentiableWithinAt
  have hv : IsOpen {z : ℂ | 2 < z.re} := isOpen_lt continuous_const continuous_re
  have near : A =ᶠ[𝓝 (3 : ℂ)] B := by
    filter_upwards [hv.mem_nhds (show (3 : ℂ) ∈ {z : ℂ | 2 < z.re} by
      change (2 : ℝ) < (3 : ℂ).re
      norm_num)] with z hz using he z hz
  have eq : Set.EqOn A B U := (h1.analyticOnNhd ho).eqOn_of_preconnected_of_eventuallyEq
    (h2.analyticOnNhd ho) (convex_halfSpace_re_gt 0).isPreconnected (by norm_num [U]) near
  exact analyticOrderAt_congr (eventually_of_mem (ho.mem_nhds hs) eq)

namespace Curve389A1

theorem order_transfer_of_exact_level (h : ExactLevelData (model ℤ)) :
    ∃ (f : CuspForm level389Group 2) (A : ℂ → ℂ),
      (qExpansion 1 f).coeff 1 = 1 ∧
      (∀ n : ℕ, n ≠ 0 → (qExpansion 1 f).coeff (389*n) =
        (qExpansion 1 f).coeff 389 * (qExpansion 1 f).coeff n) ∧
      (∀ s : ℂ, 0 < s.re → DifferentiableAt ℂ A s) ∧
      (∀ s : ℂ, 2 < s.re → A s = (model ℚ).LSeries s) ∧
      (0 < analyticOrderAt A 1 ∧ analyticOrderAt A 1 < ⊤) ∧
      ∀ B : ℂ → ℂ, (∀ s : ℂ, 0 < s.re → DifferentiableAt ℂ B s) →
        (∀ s : ℂ, 2 < s.re → B s = (model ℚ).LSeries s) →
        ∀ s : ℂ, 0 < s.re → analyticOrderAt B s =
          analyticOrderAt (ModularForm.L (by decide : (0 : ℤ) < 2) f) s := by
  let _ : Fact (Nat.Prime 389) := ⟨prime389⟩
  obtain ⟨f, c, ho, he, _, hsum⟩ := split_form_of_exact_level h
  obtain ⟨A, hA, hS, ha⟩ := positive_finite_order_of_exact_level h
  have hc := he 1 one_ne_zero
  rw [mul_one, ho, mul_one] at hc
  refine ⟨f, A, ho, by rw [hc]; exact he, hA, hS, ha, ?_⟩
  intro B hB hb s hs
  have hk : (0 : ℤ) < 2 := by decide
  refine (continuation_order_unique hB
    (splitContinuation_regular prime389 c (CuspForm.differentiable_L hk f))
    (fun z hz => (hb z hz).trans (hsum z hz).LSeries_eq) s hs).trans ?_
  exact prime_form_order_eq (p := 389) f c ho he hs

end Curve389A1

#print axioms continuation_order_unique
#print axioms Curve389A1.order_transfer_of_exact_level

end BSD
