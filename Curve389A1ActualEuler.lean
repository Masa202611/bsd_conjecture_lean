module

public import BSDGoodReduction
public import BSDRationalEuler
public import Curve389A1Local
public import Curve389A1TwoEuler

/-! The actual Mathlib elliptic-curve Dirichlet coefficients at powers of 2. -/

@[expose] public section

namespace BSD.Curve389A1

open IsDedekindDomain NumberField WeierstrassCurve

private theorem map_model {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    (model R).map φ = model S := by
  ext <;> simp [model, map_ofNat]

private theorem all_affine_points_after_change (C : VariableChange (ZMod 2)) (x y : ZMod 2) :
    (C • model (ZMod 2)).toAffine.Nonsingular x y := by
  have hUnits : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
  obtain ⟨u, r, s, t⟩ := C
  have hu : u = 1 := Units.ext (hUnits u u.ne_zero)
  subst u
  let B := (⟨1, r, s, t⟩ : VariableChange (ZMod 2)) • model (ZMod 2)
  have hΔ₀ : (model (ZMod 2)).Δ ≠ 0 := by decide
  have hΔ : B.Δ ≠ 0 := by simp [B, variableChange_Δ, hΔ₀]
  have hEquation : ∀ r s t x y : ZMod 2,
      let B := (⟨1, r, s, t⟩ : VariableChange (ZMod 2)) • model (ZMod 2)
      y ^ 2 + B.a₁ * x * y + B.a₃ * y = x ^ 3 + B.a₂ * x ^ 2 + B.a₄ * x + B.a₆ := by decide
  exact (B.toAffine.equation_iff_nonsingular_of_Δ_ne_zero hΔ).mp
    ((B.toAffine.equation_iff x y).mpr (hEquation r s t x y))

private def primeTwo : Nat.Primes := ⟨2, Nat.prime_two⟩

private noncomputable def placeTwo : HeightOneSpectrum (𝓞 ℚ) :=
  Rat.HeightOneSpectrum.primesEquiv.symm primeTwo

private noncomputable def residueAtTwo :
    IsLocalRing.ResidueField (placeTwo.adicCompletionIntegers ℚ) ≃+* ZMod 2 := by
  have h : Rat.HeightOneSpectrum.natGenerator placeTwo = 2 :=
    congrArg Subtype.val (Rat.HeightOneSpectrum.primesEquiv.apply_symm_apply primeTwo)
  exact (rationalPlaceResidueEquiv placeTwo).trans (ZMod.ringEquivCongr h)

/-- The locally chosen minimal equation of `389a1` has the same good
reduction polynomial at 2 as the explicit smooth model. -/
private theorem actual_twoLocalPowerSeries_eq :
    ((model ℚ).baseChange (placeTwo.adicCompletion ℚ)).localPowerSeries
      (placeTwo.adicCompletionIntegers ℚ) = twoEulerSeries := by
  let R := placeTwo.adicCompletionIntegers ℚ
  let K := placeTwo.adicCompletion ℚ
  let A := model R
  let e := residueAtTwo
  have hReducedModel : (A.map (IsLocalRing.residue R)).map e.toRingHom = model (ZMod 2) := by
    rw [map_model, map_model]
  have hA : IsLocalRing.residue R A.Δ ≠ 0 := by
    intro h
    have hΔ : (model (ZMod 2)).Δ ≠ 0 := by decide
    apply hΔ
    rw [← hReducedModel, map_Δ, map_Δ, h, map_zero]
  obtain ⟨hGood, C, hChange⟩ := goodReduction_and_change_of_smooth_model (K := K) A hA
  have hBase : A.baseChange K = (model ℚ).baseChange K := by
    change A.map (algebraMap R K) = (model ℚ).map (algebraMap ℚ K)
    rw [map_model, map_model]
  let B := ((A.baseChange K).minimal R).reduction R
  have hB : B.map e.toRingHom = (C.map e.toRingHom) • model (ZMod 2) := by
    rw [show B = C • A.map (IsLocalRing.residue R) from hChange.symm,
      ← map_variableChange, hReducedModel]
  have hPoints (xy : IsLocalRing.ResidueField R × IsLocalRing.ResidueField R) :
      B.toAffine.Nonsingular xy.1 xy.2 := by
    apply (B.toAffine.map_nonsingular (f := e.toRingHom) e.injective _ _).mp
    change (B.map e.toRingHom).toAffine.Nonsingular (e xy.1) (e xy.2)
    rw [hB]
    exact all_affine_points_after_change _ _ _
  have hCount : Nat.card B.toAffine.Point = 5 := by
    calc
      _ = Nat.card (Option (ZMod 2 × ZMod 2)) := Nat.card_congr
        (B.toAffine.nonsingularPointEquiv.trans ((Equiv.subtypeUnivEquiv hPoints).trans
          (e.toEquiv.prodCongr e.toEquiv)).optionCongr)
      _ = 5 := by rw [Nat.card_eq_fintype_card]; decide
  have hSize : Nat.card (IsLocalRing.ResidueField R) = 2 :=
    (Nat.card_congr e.toEquiv).trans (by rw [Nat.card_eq_fintype_card, ZMod.card])
  change ((model ℚ).baseChange K).localPowerSeries R = twoEulerSeries
  rw [← hBase, localPowerSeries, localPolynomial, ite_eq_left hGood]
  change PowerSeries.invOfUnit (1 - Polynomial.C ((Nat.card (IsLocalRing.ResidueField R) : ℤ) + 1 -
    (Nat.card B.toAffine.Point : ℤ)) * Polynomial.X +
    Polynomial.C (Nat.card (IsLocalRing.ResidueField R) : ℤ) * Polynomial.X ^ 2 : Polynomial ℤ).toPowerSeries
    1 = _
  rw [hCount, hSize]
  change PowerSeries.invOfUnit (1 - Polynomial.C ((2 : ℤ) + 1 - 5) * Polynomial.X +
    Polynomial.C (2 : ℤ) * Polynomial.X ^ 2 : Polynomial ℤ).toPowerSeries 1 = twoEulerSeries
  simp only [show (2 : ℤ) + 1 - 5 = -2 by decide, map_neg, neg_mul, sub_neg_eq_add,
    Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_X, Polynomial.coe_one,
    Polynomial.coe_pow, twoEulerSeries]

/-- The actual curve's formal Dirichlet coefficients at every power of 2. -/
theorem actualLFunction_apply_two_pow (j : ℕ) :
    (model ℚ).LFunction (2 ^ j) = PowerSeries.coeff j twoEulerSeries := by
  have h := rationalLFunction_apply_prime_pow (model ℚ) primeTwo j
  change (model ℚ).LFunction (2 ^ j) = PowerSeries.coeff j
    (((model ℚ).baseChange (placeTwo.adicCompletion ℚ)).localPowerSeries
      (placeTwo.adicCompletionIntegers ℚ)) at h
  rwa [actual_twoLocalPowerSeries_eq] at h

#print axioms actual_twoLocalPowerSeries_eq
#print axioms actualLFunction_apply_two_pow

end BSD.Curve389A1
