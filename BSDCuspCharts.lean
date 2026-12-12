module

public import ElevenA1WeightZero
import Mathlib.Order.Filter.AtTopBot.Field

/-! Every integral cusp chart at level N admits N as a period. -/

@[expose] public section

namespace BSD

open Filter UpperHalfPlane ConjAct CongruenceSubgroup
open scoped Matrix MatrixGroups Pointwise Topology

abbrev gammaLevel (N : ℕ) : Subgroup (GL (Fin 2) ℝ) := Gamma0 N

theorem chart_period (N : ℕ) (A : SL(2, ℤ)) :
    (N : ℝ) ∈ (toConjAct (A : GL (Fin 2) ℝ)⁻¹ • gammaLevel N).strictPeriods := by
  have hN : (N : ℝ) ∈ (Gamma N : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by
    rw [strictPeriods_Gamma]
    exact AddSubgroup.mem_zmultiples _
  rw [Subgroup.mem_strictPeriods_iff] at hN ⊢
  obtain ⟨B, hb, he⟩ := hN
  rw [← he, toConjAct_inv, Subgroup.mem_inv_pointwise_smul_iff, toConjAct_smul]
  exact ⟨A * B * A⁻¹, Gamma_le_Gamma0 N ((Gamma_normal N).conj_mem B hb A),
    by simp only [map_mul, map_inv]; rfl⟩

/-- The Fourier expansion in any integral chart starts at least at
degree one in the parameter of width N. The period need not be minimal. -/
theorem cusp_chart_leading_limit {N : ℕ} [NeZero N] {k : ℤ}
    (f : CuspForm (gammaLevel N) k) (A : SL(2, ℤ)) :
    ∃ c : ℂ, Tendsto (fun z : ℍ => CuspForm.translate f (A : GL (Fin 2) ℝ) z /
      Function.Periodic.qParam N z) atImInfty (𝓝 c) := by
  let g : GL (Fin 2) ℝ := A
  have hg : g ∈ 𝒮ℒ := ⟨A, rfl⟩
  let _ : (toConjAct g⁻¹ • gammaLevel N).IsArithmetic :=
    Subgroup.isArithmetic_conj_of_mem (H := 𝒮ℒ) (inv_mem hg)
  let F := CuspForm.translate f g
  have hw : (N : ℝ) ∈ (toConjAct g⁻¹ • gammaLevel N).strictPeriods := chart_period N A
  have hn : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  refine ⟨(qExpansion N F).coeff 1, ?_⟩
  have h := cusp_residual_limit hn (f := fun z => F z)
    (a := fun j => (qExpansion N F).coeff j)
    (ModularForm.hasSum_qExpansion (Γ := toConjAct g⁻¹ • gammaLevel N) F hn hw) 1
    (fun j hj => by
      rw [Nat.lt_one_iff.mp hj]
      exact CuspFormClass.qExpansion_coeff_zero F hn hw)
  simp only [pow_one] at h
  exact h

/-- At any chart a simple leading term in the denominator suffices.
The numerator may vanish to higher order. -/
theorem chart_ratio_limit {N : ℕ} [NeZero N] {k : ℤ}
    (f : CuspForm (gammaLevel N) k) (A : SL(2, ℤ))
    (D : ℍ → ℂ) {b : ℂ} (hb : b ≠ 0)
    (hD : Tendsto (fun z : ℍ => D z / Function.Periodic.qParam N z)
      atImInfty (𝓝 b)) :
    ∃ c : ℂ, Tendsto (fun z : ℍ => CuspForm.translate f (A : GL (Fin 2) ℝ) z / D z)
      atImInfty (𝓝 c) := by
  obtain ⟨a, ha⟩ := cusp_chart_leading_limit f A
  refine ⟨a / b, (ha.div hD hb).congr' (Eventually.of_forall fun z => ?_)⟩
  exact div_div_div_cancel_right₀ (Function.Periodic.qParam_ne_zero _) _ _

#print axioms chart_ratio_limit
#print axioms chart_period
#print axioms cusp_chart_leading_limit

end BSD
