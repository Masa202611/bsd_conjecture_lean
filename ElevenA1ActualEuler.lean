module

public import BSDRationalEuler
public import ElevenA1ReductionEleven
import Mathlib.Tactic.NormNum

/-! The Euler factor of the actual curve `11a1` at its bad prime. -/

@[expose] public section

namespace BSD.ElevenA1

open IsDedekindDomain NumberField WeierstrassCurve

private def primeEleven : Nat.Primes := ⟨11, by decide⟩

/-- The rational place associated to the prime eleven. -/
noncomputable def placeEleven : HeightOneSpectrum (𝓞 ℚ) :=
  Rat.HeightOneSpectrum.primesEquiv.symm ⟨11, by decide⟩

private noncomputable def residueAtEleven :
    IsLocalRing.ResidueField (placeEleven.adicCompletionIntegers ℚ) ≃+* ZMod 11 := by
  have h : Rat.HeightOneSpectrum.natGenerator placeEleven = 11 :=
    congrArg Subtype.val (Rat.HeightOneSpectrum.primesEquiv.apply_symm_apply primeEleven)
  exact (rationalPlaceResidueEquiv placeEleven).trans (ZMod.ringEquivCongr h)

/-- The local polynomial of `11a1` at 11 on Mathlib's chosen minimal equation. -/
theorem actualLocalPolynomial_eleven :
    ((model ℚ).baseChange (placeEleven.adicCompletion ℚ)).localPolynomial
      (placeEleven.adicCompletionIntegers ℚ) = 1 - Polynomial.X := by
  let R := placeEleven.adicCompletionIntegers ℚ
  let K := placeEleven.adicCompletion ℚ
  let A := model R
  let : CharZero R := ⟨fun m n h => by
    have hQ : (m : ℚ) = (n : ℚ) := (algebraMap ℚ K).injective (by
      simpa only [map_natCast] using congrArg (algebraMap R K) h)
    exact_mod_cast hQ⟩
  have hSplit := splitMultiplicativeReduction_eleven (K := K) residueAtEleven.toRingHom
  have hBase : A.baseChange K = (model ℚ).baseChange K := by
    change A.map (algebraMap R K) = (model ℚ).map (algebraMap ℚ K)
    rw [map_model, map_model]
  change ((model ℚ).baseChange K).localPolynomial R = _
  rw [← hBase, localPolynomial,
    ite_eq_right (fun hGood => hSplit.badReduction.ne hGood.goodReduction), ite_eq_left hSplit]

/-- Every coefficient at a power of 11 is one in the curve's formal Euler product. -/
theorem actualLFunction_apply_eleven_pow (j : ℕ) : (model ℚ).LFunction (11 ^ j) = 1 := by
  have h := rationalLFunction_apply_prime_pow (model ℚ) primeEleven j
  change (model ℚ).LFunction (11 ^ j) = PowerSeries.coeff j
    (((model ℚ).baseChange (placeEleven.adicCompletion ℚ)).localPowerSeries
      (placeEleven.adicCompletionIntegers ℚ)) at h
  rw [h, localPowerSeries, actualLocalPolynomial_eleven]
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

#print axioms actualLocalPolynomial_eleven
#print axioms actualLFunction_apply_eleven_pow

end BSD.ElevenA1
