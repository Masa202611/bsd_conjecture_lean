module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Reduction
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Detecting split multiplicative reduction from an explicit integral equation. -/

@[expose] public section

namespace BSD

open Polynomial WeierstrassCurve IsDiscreteValuationRing IsDedekindDomain.HeightOneSpectrum

private theorem tangent_splits {F : Type*} [Field F] (A : WeierstrassCurve F)
    (hTwo : (2 : F) ≠ 0) (hFour : A.c₄ ≠ 0) (hSquare : IsSquare (-(A.c₄ * A.c₆))) :
    (C A.c₄ * X ^ 2 + C (A.a₁ * A.c₄) * X -
      C (54 * A.b₆ - 3 * A.b₂ * A.b₄ + A.a₂ * A.c₄)).Splits := by
  obtain ⟨d, hd⟩ := hSquare
  let b := A.a₁ * A.c₄
  let k := 54 * A.b₆ - 3 * A.b₂ * A.b₄ + A.a₂ * A.c₄
  let x := (-b + d) / (2 * A.c₄)
  let y := (-b - d) / (2 * A.c₄)
  have hDisc : b ^ 2 + 4 * A.c₄ * k = d * d := by
    rw [← hd]
    simp only [b, k, WeierstrassCurve.c₄, WeierstrassCurve.c₆, WeierstrassCurve.b₂]
    ring
  have hSum : A.c₄ * (x + y) = -b := by
    dsimp only [x, y]
    field_simp [hTwo, hFour]
    ring
  have hProd : A.c₄ * (x * y) = -k := by
    have hFour' : (4 : F) ≠ 0 := by rw [show (4 : F) = 2 * 2 by ring]; exact mul_ne_zero hTwo hTwo
    calc
      _ = (b ^ 2 - d * d) / (4 * A.c₄) := by
        dsimp only [x, y]
        field_simp [hTwo, hFour, hFour']
        ring
      _ = -k := (div_eq_iff (mul_ne_zero hFour' hFour)).mpr (by rw [← hDisc]; ring)
  change (C A.c₄ * X ^ 2 + C b * X - C k).Splits
  suffices hFactor : C A.c₄ * X ^ 2 + C b * X - C k =
      C A.c₄ * (X - C x) * (X - C y) by
    rw [hFactor]
    exact ((Splits.C _).mul (Splits.X_sub_C _)).mul (Splits.X_sub_C _)
  calc
    _ = C A.c₄ * X ^ 2 - C (A.c₄ * (x + y)) * X + C (A.c₄ * (x * y)) := by
      rw [hSum, hProd, map_neg, map_neg]
      ring
    _ = _ := by rw [map_mul, map_add, map_mul, map_mul]; ring

/-- A nonsingular generic equation with a nodal special fiber and a square
tangent discriminant has split multiplicative reduction on the chosen minimal model. -/
theorem splitMultiplicativeReduction_of_integral_model
    {R K : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K] (A : WeierstrassCurve R)
    (hΔ : A.Δ ≠ 0) (hBad : IsLocalRing.residue R A.Δ = 0)
    (hFour : IsLocalRing.residue R A.c₄ ≠ 0) (hTwo : (2 : IsLocalRing.ResidueField R) ≠ 0)
    (hSquare : IsSquare (-(IsLocalRing.residue R A.c₄ * IsLocalRing.residue R A.c₆))) :
    ((A.baseChange K).minimal R).HasSplitMultiplicativeReduction R := by
  let W := A.baseChange K
  let M := W.minimal R
  let changeOfModel := (W.exists_isMinimal R).choose
  let v := (IsDiscreteValuationRing.maximalIdeal R).valuation K
  let : IsIntegral R W := ⟨A, rfl⟩
  have hChange : changeOfModel • W = M := rfl
  have hBack : changeOfModel⁻¹ • M = W := by rw [← hChange, inv_smul_smul]
  have hBackIntegral : IsIntegral R (changeOfModel⁻¹ • M) :=
    hBack.symm ▸ inferInstanceAs (IsIntegral R W)
  have hVal (B : WeierstrassCurve K) [IsIntegral R B] :
      (valuation_Δ_aux R B).val = v B.Δ := valuation_Δ_aux_eq_of_isIntegral R B
  have hMax : v W.Δ ≤ v M.Δ := by
    have h := (IsMinimal.val_Δ_maximal (R := R) (W := M)).2 hBackIntegral
    by_contra! hlt
    have hltAux : valuation_Δ_aux R ((1 : VariableChange K) • M) <
        valuation_Δ_aux R (changeOfModel⁻¹ • M) := by
      change (valuation_Δ_aux R ((1 : VariableChange K) • M)).val <
        (valuation_Δ_aux R (changeOfModel⁻¹ • M)).val
      rw [one_smul, hBack, hVal, hVal]
      exact hlt
    exact hltAux.not_ge (h hltAux.le)
  have hWΔ : W.Δ ≠ 0 := by
    change (A.map (algebraMap R K)).Δ ≠ 0
    rw [map_Δ]
    exact (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr hΔ
  have hWc₄ : v W.c₄ = 1 := by
    change v (A.map (algebraMap R K)).c₄ = 1
    rw [map_c₄, valuation_eq_one_iff_notMem]
    exact fun h => hFour ((IsLocalRing.residue_eq_zero_iff _).mpr h)
  have hScaleModel : v M.c₄ ≤ 1 := by
    rw [← integralModel_c₄_eq R M]
    exact valuation_le_one _ _
  let k : K := ↑changeOfModel.u⁻¹
  have hScaleΔ : v M.Δ = v k ^ 12 * v W.Δ := by
    rw [← hChange, variableChange_Δ, map_mul, map_pow]
  have hScale₄ : v M.c₄ = v k ^ 4 := by
    rw [← hChange, variableChange_c₄, map_mul, map_pow, hWc₄, mul_one]
  have hScale : v k = 1 := by
    apply le_antisymm
    · apply (pow_le_one_iff_of_nonneg zero_le (by decide : (4 : ℕ) ≠ 0)).mp
      rwa [← hScale₄]
    · apply (one_le_pow_iff_of_nonneg zero_le (by decide : (12 : ℕ) ≠ 0)).mp
      have hle : 1 * v W.Δ ≤ v k ^ 12 * v W.Δ := by
        simpa only [one_mul, ← hScaleΔ] using hMax
      exact le_of_mul_le_mul_right hle (v.pos_iff.mpr hWΔ)
  have hValBad : v M.Δ < 1 := by
    rw [hScaleΔ, hScale, one_pow, one_mul]
    change v (A.map (algebraMap R K)).Δ < 1
    rw [map_Δ, valuation_lt_one_iff_mem]
    exact (IsLocalRing.residue_eq_zero_iff _).mp hBad
  have hValFour : v M.c₄ = 1 := by rw [hScale₄, hScale, one_pow]
  have hMem : k ∈ MonoidHom.mker v := hScale
  rw [mker_valuation_eq_isUnitSubmonoid] at hMem
  obtain ⟨a, haUnit, ha⟩ := hMem
  let I := M.integralModel R
  have hI₄ : I.c₄ = a ^ 4 * A.c₄ := by
    apply IsFractionRing.injective R K
    rw [integralModel_c₄_eq, ← hChange, variableChange_c₄, map_mul, map_pow, ha, ← map_c₄]
    rfl
  have hI₆ : I.c₆ = a ^ 6 * A.c₆ := by
    apply IsFractionRing.injective R K
    rw [integralModel_c₆_eq, ← hChange, variableChange_c₆, map_mul, map_pow, ha, ← map_c₆]
    rfl
  let e := IsLocalRing.residue R
  have hR₄ : (I.map e).c₄ ≠ 0 := by
    rw [map_c₄, hI₄, map_mul, map_pow]
    exact mul_ne_zero (pow_ne_zero _ ((show IsUnit a from haUnit).map e).ne_zero) hFour
  have hRSquare : IsSquare (-((I.map e).c₄ * (I.map e).c₆)) := by
    obtain ⟨s, hs⟩ := hSquare
    refine ⟨e a ^ 5 * s, ?_⟩
    rw [map_c₄, map_c₆, hI₄, hI₆, map_mul, map_mul, map_pow, map_pow]
    calc
      _ = e a ^ 10 * -(e A.c₄ * e A.c₆) := by ring
      _ = _ := by rw [hs]; ring
  refine
    { badReduction := hValBad
      multiplicativeReduction := hValFour
      splitMultiplicativeReduction := ?_ }
  change ((C I.c₄ * X ^ 2 + C (I.a₁ * I.c₄) * X -
    C (54 * I.b₆ - 3 * I.b₂ * I.b₄ + I.a₂ * I.c₄)).map e).Splits
  simpa only [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_C, Polynomial.map_ofNat, map_c₄, map_b₂, map_b₄, map_b₆, map_mul, map_sub,
    map_add, map_ofNat, map_a₁, map_a₂] using tangent_splits (I.map e) hTwo hR₄ hRSquare

#print axioms splitMultiplicativeReduction_of_integral_model

end BSD
