module

public import BSDPrimeFunctionalEquation
public import BSDAnalyticNormalization
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! The bad coefficient determines the parity of the central order. -/

@[expose] public section
namespace BSD

open UpperHalfPlane Complex Filter
open scoped Topology

theorem order_L_eq_completed {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic]
    {k : ℤ} (hk : 0 < k) (f : CuspForm Γ k) :
    analyticOrderAt (ModularForm.L hk f) 1 = analyticOrderAt (ModularForm.Λ hk f) 1 := by
  let u := fun s : ℂ => 2 * (Gammaℂ s)⁻¹
  have hu : AnalyticAt ℂ u 1 := (differentiable_Gammaℂ_inv.const_mul 2).analyticAt 1
  have hn : u 1 ≠ 0 := by
    simp [u, Gammaℂ_one, Real.pi_ne_zero]
  have he : ModularForm.L hk f =ᶠ[𝓝 1] (fun s => u s * ModularForm.Λ hk f s) := by
    filter_upwards [eventually_ne_nhds (one_ne_zero : (1 : ℂ) ≠ 0)] with s hs
    rw [ModularForm.L_apply_of_ne_zero hk f hs, div_eq_mul_inv, mul_comm]
  exact (analyticOrderAt_congr he).trans
    (analyticOrderAt_mul_unit ((CuspForm.differentiable_Λ hk f).analyticAt 1) hu hn)

theorem sign_of_scaled_reflection {F u : ℂ → ℂ} (hF : AnalyticAt ℂ F 1)
    (hu : AnalyticAt ℂ u 1) (he : ∀ s : ℂ, F (2-s) = u s * F s)
    {r : ℕ} (hr : analyticOrderAt F 1 = r) : u 1 = (-1 : ℂ)^r := by
  have hn := ((analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero hF).mp hr).2
  have h := leadingTaylor_mul_eq (r := r) hF hu hr.ge
  rw [← show (fun s => F (2-s)) = (fun s => u s * F s) from funext he,
    iteratedDeriv_comp_const_sub] at h
  simp only [smul_eq_mul, show (2 : ℂ)-1 = 1 by norm_num, mul_div_assoc] at h
  exact mul_right_cancel₀ (div_ne_zero hn (by exact_mod_cast r.factorial_ne_zero)) h.symm

theorem prime_order_sign {p : ℕ} [Fact p.Prime] (f : CuspForm (gammaLevel p) 2)
    (c : ℂ) (he : ∀ n : ℕ, n ≠ 0 →
      (qExpansion 1 f).coeff (p*n) = c * (qExpansion 1 f).coeff n)
    {r : ℕ} (hr : analyticOrderAt (ModularForm.L (by decide : (0 : ℤ) < 2) f) 1 = r) :
    c = (-1 : ℂ)^r := by
  have hw : (1 : ℝ) ∈ (gammaLevel p).strictPeriods := by
    rw [← CongruenceSubgroup.strictWidthInfty_Gamma0 p]
    exact (gammaLevel p).strictWidthInfty_mem_strictPeriods
  have hf := prime_functional_equation f c (by
    intro n
    by_cases h : n = 0
    · rw [h, mul_zero, CuspFormClass.qExpansion_coeff_zero f one_pos hw, mul_zero]
    exact he n h)
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne p
  have hd : Differentiable ℂ (fun s : ℂ => (p : ℂ)^s) :=
    fun _ => differentiableAt_id.const_cpow (Or.inl hp)
  rw [order_L_eq_completed] at hr
  have h := sign_of_scaled_reflection ((CuspForm.differentiable_Λ _ f).analyticAt 1)
    (((hd.div_const (p : ℂ)).const_mul c).analyticAt 1) hf hr
  simpa [hp] using h

#print axioms order_L_eq_completed
#print axioms sign_of_scaled_reflection
#print axioms prime_order_sign

end BSD
