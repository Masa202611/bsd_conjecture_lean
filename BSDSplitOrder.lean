module

public import BSDSplitContinuation
public import BSDPrimeFricke
public import Mathlib.NumberTheory.ModularForms.LFunction
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Analytic.Order

/-! Replacing a local factor by the split factor preserves all zero multiplicities
in the open right half-plane, even before identifying the sign. -/

@[expose] public section
namespace BSD

open Complex UpperHalfPlane

theorem local_factor_ne_zero {p : ℕ} (hp : p.Prime) {c s : ℂ} (hc : ‖c‖ ≤ 1)
    (hs : 0 < s.re) : 1 - c / (p : ℂ)^s ≠ 0 := by
  have hi : 1 < ‖(p : ℂ)^s‖ := by
    rw [norm_natCast_cpow_of_re_ne_zero p hs.ne']
    exact Real.one_lt_rpow (by exact_mod_cast hp.one_lt) hs
  intro h
  have he := (div_eq_iff (ne_zero_of_norm_ne_zero (lt_trans zero_lt_one hi).ne')).mp
    (sub_eq_zero.mp h).symm
  rw [one_mul] at he
  exact hi.not_ge (he ▸ hc)

theorem split_order_eq {p : ℕ} (hp : p.Prime) {c : ℂ} (hc : ‖c‖ ≤ 1)
    {F : ℂ → ℂ} (hF : Differentiable ℂ F) {s : ℂ} (hs : 0 < s.re) :
    analyticOrderAt (splitContinuation p c F) s = analyticOrderAt F s := by
  let G := splitContinuation p c (fun _ => 1)
  have hg : DifferentiableOn ℂ G {z : ℂ | 0 < z.re} := fun z hz =>
    (splitContinuation_regular hp c (differentiable_const 1) z hz).differentiableWithinAt
  have ha : AnalyticAt ℂ G s := hg.analyticOnNhd (isOpen_lt continuous_const continuous_re) s hs
  have hn : G s ≠ 0 := div_ne_zero (mul_ne_zero (local_factor_ne_zero hp hc hs) one_ne_zero)
    (split_denominator_ne_zero hp hs)
  have he : splitContinuation p c F = G * F := by
    funext z
    simp only [G, splitContinuation, Pi.mul_apply, mul_one, div_mul_eq_mul_div]
  rw [he, analyticOrderAt_mul ha (hF.analyticAt s), ha.analyticOrderAt_eq_zero.mpr hn, zero_add]

theorem prime_form_order_eq {p : ℕ} [Fact p.Prime] (f : CuspForm (gammaLevel p) 2)
    (c : ℂ) (ho : (qExpansion 1 f).coeff 1 = 1)
    (he : ∀ n : ℕ, n ≠ 0 → (qExpansion 1 f).coeff (p*n) = c * (qExpansion 1 f).coeff n)
    {s : ℂ} (hs : 0 < s.re) :
    analyticOrderAt (splitContinuation p c (ModularForm.L (by decide : (0 : ℤ) < 2) f)) s =
      analyticOrderAt (ModularForm.L (by decide : (0 : ℤ) < 2) f) s := by
  have hw : (1 : ℝ) ∈ (gammaLevel p).strictPeriods := by
    rw [← CongruenceSubgroup.strictWidthInfty_Gamma0 p]
    exact (gammaLevel p).strictWidthInfty_mem_strictPeriods
  have hsq := prime_eigenvalue_sq f c ho (by
    intro n
    by_cases h : n = 0
    · rw [h, mul_zero, CuspFormClass.qExpansion_coeff_zero f one_pos hw, mul_zero]
    exact he n h)
  apply split_order_eq (Fact.out : p.Prime) _ (CuspForm.differentiable_L _ f) hs
  rcases sq_eq_one_iff.mp hsq with h | h <;> simp [h]

#print axioms local_factor_ne_zero
#print axioms split_order_eq
#print axioms prime_form_order_eq

end BSD
