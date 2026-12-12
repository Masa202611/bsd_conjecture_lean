module

public import BSDCuspCharts
import Mathlib.Tactic.Ring

/-! A two-chart boundedness criterion at prime level. -/

@[expose] public section

namespace BSD

open UpperHalfPlane ModularGroup CongruenceSubgroup
open scoped MatrixGroups

theorem prime_chart_cover (p : ℕ) [Fact p.Prime] (A : SL(2, ℤ)) :
    A ∈ Gamma0 p ∨ ∃ j : ℤ, A * (S * T ^ j)⁻¹ ∈ Gamma0 p := by
  by_cases hc : (A 1 0 : ZMod p) = 0
  · exact Or.inl (Gamma0_mem.mpr hc)
  let j : ℤ := ((A 1 1 : ZMod p) / (A 1 0 : ZMod p)).val
  have hj : (j : ZMod p) = (A 1 1 : ZMod p) / (A 1 0 : ZMod p) := by
    simp [j]
  right
  refine ⟨j, Gamma0_mem.mpr ?_⟩
  have hEntry (B : SL(2, ℤ)) : (A * B⁻¹) 1 0 = A 1 0 * B 1 1 - A 1 1 * B 1 0 := by
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv,
      Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
    simp [sub_eq_add_neg]
  have hB : (S * T ^ j) 1 1 = j ∧ (S * T ^ j) 1 0 = 1 := by
    simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
      coe_T_zpow, S]
  rw [hEntry, hB.1, hB.2, mul_one, Int.cast_sub, Int.cast_mul, hj, mul_div_cancel₀ _ hc, sub_self]

theorem prime_chart_bounded (p : ℕ) [Fact p.Prime] (r : ℍ → ℂ)
    (inv : ∀ A : SL(2, ℤ), A ∈ Gamma0 p → ∀ z : ℍ, r (A • z) = r z)
    (hinf : IsBoundedAtImInfty r)
    (hs : IsBoundedAtImInfty (fun z : ℍ => r (S • z))) (A : SL(2, ℤ)) :
    IsBoundedAtImInfty (fun z : ℍ => r (A • z)) := by
  rcases prime_chart_cover p A with ha | ⟨j, hj⟩
  · simp only [inv A ha]
    exact hinf
  obtain ⟨M, y, hy⟩ := isBoundedAtImInfty_iff.mp hs
  refine isBoundedAtImInfty_iff.mpr ⟨M, y, fun z hz => ?_⟩
  have h := inv _ hj ((S * T ^ j) • z)
  rw [← mul_smul, inv_mul_cancel_right, mul_smul, modular_T_zpow_smul] at h
  rw [h]
  exact hy _ (by simpa only [vadd_im] using hz)

/-- An invariant holomorphic function at prime level extends to a
weight-zero form once the two representative bounds are known. -/
noncomputable def primeWeightZero (p : ℕ) [Fact p.Prime] (r : ℍ → ℂ)
    (inv : ∀ A : SL(2, ℤ), A ∈ Gamma0 p → ∀ z : ℍ, r (A • z) = r z)
    (hol : DifferentiableOn ℂ (r ∘ ofComplex) {z | 0 < z.im})
    (hinf : IsBoundedAtImInfty r)
    (hs : IsBoundedAtImInfty (fun z : ℍ => r (S • z))) :
    ModularForm (gammaLevel p) 0 where
  toFun := r
  holo' := mdifferentiable_iff.mpr hol
  slash_action_eq' := by
    rintro _ ⟨A, ha, rfl⟩
    funext z
    exact (ModularForm.slash_action_eq'_iff 0 r A z).mpr (by
      rw [zpow_zero, one_mul]
      exact inv A ha z)
  bdd_at_cusps' hc := by
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
    rw [OnePoint.isBoundedAt_iff_forall_SL2Z hc]
    intro A _
    simpa only [ModularForm.SL_slash_def, neg_zero, zpow_zero, mul_one] using
      prime_chart_bounded p r inv hinf hs A

#print axioms prime_chart_cover
#print axioms prime_chart_bounded
#print axioms primeWeightZero

end BSD
