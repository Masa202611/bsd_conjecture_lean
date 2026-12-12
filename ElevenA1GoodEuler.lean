module

public import BSDAffinePointCount
public import BSDGoodReduction
public import BSDRationalEuler
public import ElevenA1Local

/-! Every good Euler factor of `11a1` comes from the explicit integral model. -/

@[expose] public section

namespace BSD.ElevenA1

open IsDedekindDomain NumberField WeierstrassCurve

private theorem pointCount_eq_card {p : ℕ} [NeZero p] [Fact p.Prime] (hp : GoodPrime p) :
    Nat.card (model (ZMod p)).toAffine.Point = pointCount p := by
  let W := model (ZMod p)
  let e := Equiv.subtypeEquivRight (p := fun xy : ZMod p × ZMod p =>
    W.toAffine.Nonsingular xy.1 xy.2) (q := fun xy => homogeneous xy.1 xy.2 1 = 0)
    (fun xy => by
      rw [← W.toAffine.equation_iff_nonsingular_of_Δ_ne_zero hp.2, Affine.equation_iff']
      simp [W, homogeneous])
  rw [Nat.card_congr (W.toAffine.nonsingularPointEquiv.trans e.optionCongr),
    Nat.card_eq_fintype_card]
  rfl

/-- At every prime of good reduction, the polynomial from the explicit
point count is the local polynomial in Mathlib's elliptic-curve Euler product. -/
theorem actualLocalPolynomial_of_goodPrime {p : ℕ} [NeZero p] (hp : GoodPrime p) :
    let v : HeightOneSpectrum (𝓞 ℚ) := Rat.HeightOneSpectrum.primesEquiv.symm ⟨p, hp.1⟩
    ((model ℚ).baseChange (v.adicCompletion ℚ)).localPolynomial (v.adicCompletionIntegers ℚ) =
      goodLocalPolynomial p hp := by
  let v : HeightOneSpectrum (𝓞 ℚ) := Rat.HeightOneSpectrum.primesEquiv.symm ⟨p, hp.1⟩
  let R := v.adicCompletionIntegers ℚ
  let K := v.adicCompletion ℚ
  let A := model R
  let : Fact p.Prime := ⟨hp.1⟩
  have hv : Rat.HeightOneSpectrum.natGenerator v = p :=
    congrArg Subtype.val (Rat.HeightOneSpectrum.primesEquiv.apply_symm_apply ⟨p, hp.1⟩)
  let e := (rationalPlaceResidueEquiv v).trans (ZMod.ringEquivCongr hv)
  have hModel : (A.map (IsLocalRing.residue R)).map e.toRingHom = model (ZMod p) := by
    rw [map_model, map_model]
  have hSmooth : IsLocalRing.residue R A.Δ ≠ 0 := by
    intro h
    apply hp.2
    rw [← hModel, map_Δ, map_Δ, h, map_zero]
  obtain ⟨hGood, C, hChange⟩ := goodReduction_and_change_of_smooth_model (K := K) A hSmooth
  have hBase : A.baseChange K = (model ℚ).baseChange K := by
    change A.map (algebraMap R K) = (model ℚ).map (algebraMap ℚ K)
    rw [map_model, map_model]
  let B := ((A.baseChange K).minimal R).reduction R
  have hB : B.map e.toRingHom = C.map e.toRingHom • model (ZMod p) := by
    rw [show B = C • A.map (IsLocalRing.residue R) from hChange.symm,
      ← map_variableChange, hModel]
  have hCard : Nat.card B.toAffine.Point = pointCount p := by
    let ePoints := (e.toEquiv.prodCongr e.toEquiv).subtypeEquiv
      (p := fun xy => B.toAffine.Nonsingular xy.1 xy.2)
      (q := fun xy => (B.map e.toRingHom).toAffine.Nonsingular xy.1 xy.2)
      (fun xy => (B.toAffine.map_nonsingular (f := e.toRingHom) e.injective xy.1 xy.2).symm)
    calc
      _ = Nat.card (B.map e.toRingHom).toAffine.Point := Nat.card_congr
        (B.toAffine.nonsingularPointEquiv.trans
          (ePoints.optionCongr.trans (B.map e.toRingHom).toAffine.nonsingularPointEquiv.symm))
      _ = _ := by rw [hB, affinePoint_card_variableChange _ hp.2, pointCount_eq_card hp]
  have hResidue : Nat.card (IsLocalRing.ResidueField R) = p := (rationalPlaceResidueCard v).trans hv
  change ((model ℚ).baseChange K).localPolynomial R = goodLocalPolynomial p hp
  rw [← hBase, localPolynomial, ite_eq_left hGood]
  change 1 - Polynomial.C ((Nat.card (IsLocalRing.ResidueField R) : ℤ) + 1 -
    (Nat.card B.toAffine.Point : ℤ)) * Polynomial.X +
      Polynomial.C (Nat.card (IsLocalRing.ResidueField R) : ℤ) * Polynomial.X ^ 2 = _
  rw [hCard, hResidue]
  rfl

/-- The actual Dirichlet coefficients at all powers of a good prime are
the coefficients of the inverse of the polynomial from the explicit point count. -/
theorem actualLFunction_apply_goodPrime_pow {p : ℕ} [NeZero p] (hp : GoodPrime p) (j : ℕ) :
    (model ℚ).LFunction (p ^ j) = PowerSeries.coeff j
      (PowerSeries.invOfUnit (goodLocalPolynomial p hp).toPowerSeries 1) := by
  have h := rationalLFunction_apply_prime_pow (model ℚ) ⟨p, hp.1⟩ j
  rw [h, localPowerSeries, actualLocalPolynomial_of_goodPrime hp]

#print axioms actualLocalPolynomial_of_goodPrime
#print axioms actualLFunction_apply_goodPrime_pow

end BSD.ElevenA1
