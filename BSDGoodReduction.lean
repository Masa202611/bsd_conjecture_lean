module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Reduction

/-! Comparing a smooth integral model to the chosen minimal equation. -/

@[expose] public section

namespace BSD

open WeierstrassCurve IsDiscreteValuationRing IsDedekindDomain.HeightOneSpectrum

/-- If an integral equation has nonzero reduced discriminant, the chosen
minimal equation has good reduction and differs after reduction by an integral
change of variables. -/
theorem goodReduction_and_change_of_smooth_model
    {R K : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K] (A : WeierstrassCurve R)
    (hA : IsLocalRing.residue R A.Δ ≠ 0) :
    ((A.baseChange K).minimal R).HasGoodReduction R ∧
      ∃ C : VariableChange (IsLocalRing.ResidueField R),
        C • A.map (IsLocalRing.residue R) = ((A.baseChange K).minimal R).reduction R := by
  let W := A.baseChange K
  let M := W.minimal R
  let C := (W.exists_isMinimal R).choose
  have hChange : C • W = M := rfl
  let v := (IsDiscreteValuationRing.maximalIdeal R).valuation K
  let : IsIntegral R W := ⟨A, rfl⟩
  have hValW : v W.Δ = 1 := by
    change v (A.map (algebraMap R K)).Δ = 1
    rw [map_Δ, valuation_eq_one_iff_notMem]
    exact fun hm => hA ((IsLocalRing.residue_eq_zero_iff _).mpr hm)
  have hBack : C⁻¹ • M = W := by rw [← hChange, inv_smul_smul]
  have hBackIntegral : IsIntegral R (C⁻¹ • M) := hBack.symm ▸ inferInstanceAs (IsIntegral R W)
  have hAuxBack : (valuation_Δ_aux R (C⁻¹ • M)).val = 1 := by
    rw [hBack, valuation_Δ_aux_eq_of_isIntegral]
    exact hValW
  have hLe : valuation_Δ_aux R ((1 : VariableChange K) • M) ≤ valuation_Δ_aux R (C⁻¹ • M) := by
    change (valuation_Δ_aux R ((1 : VariableChange K) • M)).val ≤
      (valuation_Δ_aux R (C⁻¹ • M)).val
    rw [hAuxBack]
    exact (valuation_Δ_aux R ((1 : VariableChange K) • M)).property
  have hGe := (IsMinimal.val_Δ_maximal (R := R) (W := M)).2 hBackIntegral hLe
  have hValM : v M.Δ = 1 := by
    have hEq : valuation_Δ_aux R ((1 : VariableChange K) • M) =
        valuation_Δ_aux R (C⁻¹ • M) := le_antisymm hLe hGe
    rw [one_smul] at hEq
    rw [← valuation_Δ_aux_eq_of_isIntegral R M, hEq]
    exact hAuxBack
  have hUnit : v (C.u : K) = 1 := by
    have h := hValM
    rw [← hChange, variableChange_Δ, map_mul, map_pow, hValW, mul_one] at h
    have huInv := (pow_eq_one_iff_of_nonneg zero_le (by decide : (12 : ℕ) ≠ 0)).mp h
    rwa [Units.val_inv_eq_inv_val, map_inv₀, inv_eq_one] at huInv
  have hMem : (C.u : K) ∈ MonoidHom.mker v := hUnit
  rw [mker_valuation_eq_isUnitSubmonoid] at hMem
  obtain ⟨a, ha, haC⟩ := hMem
  have haUnit : IsUnit a := ha
  obtain ⟨CR, hCR⟩ := variableChange_integral_of_u_integral hChange
    (u := haUnit.unit) (by simpa using haC)
  have hModel : CR • A = integralModel R M := by
    apply WeierstrassCurve.map_injective (IsFractionRing.injective R K)
    change (CR • A).map (algebraMap R K) = (integralModel R M).map (algebraMap R K)
    rw [← map_variableChange, show CR.map (algebraMap R K) = C from hCR]
    exact hChange.trans (baseChange_integralModel_eq R M).symm
  have hGood : M.HasGoodReduction R := { goodReduction := hValM }
  refine ⟨hGood, CR.map (IsLocalRing.residue R), ?_⟩
  rw [map_variableChange, hModel]
  rfl

#print axioms goodReduction_and_change_of_smooth_model

end BSD
