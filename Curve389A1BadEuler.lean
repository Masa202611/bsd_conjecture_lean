module

public import Curve389A1Local
public import BSDPrimeHeckeTest
public import BSDRationalEuler
public import BSDSplitReduction
import Mathlib.Tactic.NormNum

/-! Split multiplicative reduction of the Cremona 389a1 equation. -/

@[expose] public section

namespace BSD.Curve389A1

open WeierstrassCurve IsDedekindDomain NumberField

theorem map_model {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    (model R).map φ = model S := by
  ext <;> simp [model, map_ofNat]

/-- The model of `389a1` over a discrete valuation ring with residue field of
order 389 has split multiplicative reduction on Mathlib’s minimal equation. -/
theorem splitMultiplicativeReduction_conductor
    {R K : Type*} [CommRing R] [IsDomain R] [CharZero R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    (e : IsLocalRing.ResidueField R →+* ZMod 389) :
    (((model R).baseChange K).minimal R).HasSplitMultiplicativeReduction R := by
  let : Fact (1 < (389 : ℕ)) := ⟨by decide⟩
  let A := model R
  let ρ := IsLocalRing.residue R
  have hReduced : (A.map ρ).map e = model (ZMod 389) := by rw [map_model, map_model]
  have hΔ : A.Δ ≠ 0 := by
    change (model R).Δ ≠ 0
    rw [← map_model (Int.castRingHom R), map_Δ, discriminant]
    norm_num
  have hcΔ : e (ρ A.Δ) = (model (ZMod 389)).Δ := by
    simpa only [map_Δ] using congrArg WeierstrassCurve.Δ hReduced
  have hc₄ : e (ρ A.c₄) = (model (ZMod 389)).c₄ := by
    simpa only [map_c₄] using congrArg WeierstrassCurve.c₄ hReduced
  have hc₆ : e (ρ A.c₆) = (model (ZMod 389)).c₆ := by
    simpa only [map_c₆] using congrArg WeierstrassCurve.c₆ hReduced
  have hBad : ρ A.Δ = 0 := by
    apply e.injective
    rw [map_zero, hcΔ]
    decide +kernel
  have hFour : ρ A.c₄ ≠ 0 := by
    intro hz
    have hv := congrArg e hz
    rw [hc₄, map_zero] at hv
    exact (by decide : (model (ZMod 389)).c₄ ≠ 0) hv
  have hTwo : (2 : IsLocalRing.ResidueField R) ≠ 0 := by
    intro hz
    have hv := congrArg e hz
    rw [map_ofNat, map_zero] at hv
    exact (by decide : (2 : ZMod 389) ≠ 0) hv
  have hSquare : IsSquare (-(ρ A.c₄ * ρ A.c₆)) := by
    refine ⟨87, e.injective ?_⟩
    rw [map_neg, map_mul, map_mul, map_ofNat, hc₄, hc₆]
    decide +kernel
  exact splitMultiplicativeReduction_of_integral_model (K := K) A
    hΔ hBad hFour hTwo hSquare

private def primeConductor : Nat.Primes := ⟨389, prime389⟩

/-- The rational place associated to the prime 389. -/
noncomputable def placeConductor : HeightOneSpectrum (𝓞 ℚ) :=
  Rat.HeightOneSpectrum.primesEquiv.symm ⟨389, prime389⟩

private noncomputable def residueAtConductor :
    IsLocalRing.ResidueField (placeConductor.adicCompletionIntegers ℚ) ≃+* ZMod 389 := by
  have h : Rat.HeightOneSpectrum.natGenerator placeConductor = 389 :=
    congrArg Subtype.val (Rat.HeightOneSpectrum.primesEquiv.apply_symm_apply primeConductor)
  exact (rationalPlaceResidueEquiv placeConductor).trans (ZMod.ringEquivCongr h)

/-- The local polynomial of `389a1` at 389 on Mathlib's chosen minimal equation. -/
theorem actualLocalPolynomial_conductor :
    ((model ℚ).baseChange (placeConductor.adicCompletion ℚ)).localPolynomial
      (placeConductor.adicCompletionIntegers ℚ) = 1 - Polynomial.X := by
  let R := placeConductor.adicCompletionIntegers ℚ
  let K := placeConductor.adicCompletion ℚ
  let A := model R
  let : CharZero R := ⟨fun m n h => by
    have hQ : (m : ℚ) = (n : ℚ) := (algebraMap ℚ K).injective (by
      simpa only [map_natCast] using congrArg (algebraMap R K) h)
    exact_mod_cast hQ⟩
  have hSplit := splitMultiplicativeReduction_conductor (K := K) residueAtConductor.toRingHom
  have hBase : A.baseChange K = (model ℚ).baseChange K := by
    change A.map (algebraMap R K) = (model ℚ).map (algebraMap ℚ K)
    rw [map_model, map_model]
  change ((model ℚ).baseChange K).localPolynomial R = _
  rw [← hBase, localPolynomial,
    ite_eq_right (fun hGood => hSplit.badReduction.ne hGood.goodReduction), ite_eq_left hSplit]

/-- Every coefficient at a power of 389 is one in the curve's formal Euler product. -/
theorem actualLFunction_apply_conductor_pow (j : ℕ) : (model ℚ).LFunction (389 ^ j) = 1 := by
  have h := rationalLFunction_apply_prime_pow (model ℚ) primeConductor j
  change (model ℚ).LFunction (389 ^ j) = PowerSeries.coeff j
    (((model ℚ).baseChange (placeConductor.adicCompletion ℚ)).localPowerSeries
      (placeConductor.adicCompletionIntegers ℚ)) at h
  rw [h, localPowerSeries, actualLocalPolynomial_conductor]
  simp only [Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_X]
  change PowerSeries.coeff j (PowerSeries.invOfUnit (1 - PowerSeries.X) (1 : ℤˣ)) = 1
  let a : PowerSeries ℤ := PowerSeries.invOfUnit (1 - PowerSeries.X) 1
  have ha : a * (1 - PowerSeries.X) = 1 := PowerSeries.invOfUnit_mul _ 1 (by simp)
  change PowerSeries.coeff j a = 1
  clear h
  induction j with
  | zero => simp [a, PowerSeries.coeff_zero_eq_constantCoeff_apply]
  | succ j hj =>
    have hk := congrArg (PowerSeries.coeff (R := ℤ) (j + 1)) ha
    simp only [mul_sub, mul_one, map_sub, PowerSeries.coeff_succ_mul_X,
      PowerSeries.coeff_one, Nat.succ_ne_zero, ite_false] at hk
    exact (sub_eq_zero.mp hk).trans hj

#print axioms map_model
#print axioms splitMultiplicativeReduction_conductor
#print axioms actualLocalPolynomial_conductor
#print axioms actualLFunction_apply_conductor_pow

end BSD.Curve389A1
