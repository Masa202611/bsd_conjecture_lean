module

public import ElevenA1Local
public import BSDSplitReduction
import Mathlib.Tactic.NormNum

/-! Split multiplicative reduction of the Cremona 11a1 equation. -/

@[expose] public section

namespace BSD.ElevenA1

open WeierstrassCurve

/-- The model of `11a1` over a discrete valuation ring with residue field of
order eleven has split multiplicative reduction on Mathlib’s minimal equation. -/
theorem splitMultiplicativeReduction_eleven
    {R K : Type*} [CommRing R] [IsDomain R] [CharZero R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    (e : IsLocalRing.ResidueField R →+* ZMod 11) :
    (((model R).baseChange K).minimal R).HasSplitMultiplicativeReduction R := by
  let : Fact (1 < (11 : ℕ)) := ⟨by decide⟩
  let A := model R
  let ρ := IsLocalRing.residue R
  have hReduced : (A.map ρ).map e = model (ZMod 11) := by rw [map_model, map_model]
  have hΔ : A.Δ ≠ 0 := by
    change (model R).Δ ≠ 0
    rw [← map_model (Int.castRingHom R), map_Δ, discriminant]
    norm_num
  have hcΔ : e (ρ A.Δ) = (model (ZMod 11)).Δ := by
    simpa only [map_Δ] using congrArg WeierstrassCurve.Δ hReduced
  have hc₄ : e (ρ A.c₄) = (model (ZMod 11)).c₄ := by
    simpa only [map_c₄] using congrArg WeierstrassCurve.c₄ hReduced
  have hc₆ : e (ρ A.c₆) = (model (ZMod 11)).c₆ := by
    simpa only [map_c₆] using congrArg WeierstrassCurve.c₆ hReduced
  have hBad : ρ A.Δ = 0 := by
    apply e.injective
    rw [map_zero, hcΔ, discriminant_mod]
    decide
  have hFour : ρ A.c₄ ≠ 0 := by
    intro hz
    have hv := congrArg e hz
    rw [hc₄, map_zero] at hv
    exact (by decide : (model (ZMod 11)).c₄ ≠ 0) hv
  have hTwo : (2 : IsLocalRing.ResidueField R) ≠ 0 := by
    intro hz
    have hv := congrArg e hz
    rw [map_ofNat, map_zero] at hv
    exact (by decide : (2 : ZMod 11) ≠ 0) hv
  have hSquare : IsSquare (-(ρ A.c₄ * ρ A.c₆)) := by
    refine ⟨1, e.injective ?_⟩
    rw [map_neg, map_mul, map_mul, map_one, hc₄, hc₆]
    decide
  exact splitMultiplicativeReduction_of_integral_model (K := K) A
    hΔ hBad hFour hTwo hSquare

#print axioms splitMultiplicativeReduction_eleven

end BSD.ElevenA1
