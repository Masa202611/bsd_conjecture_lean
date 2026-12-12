module

public import BSDAffinePointCount
public import BSDGoodReduction
public import BSDRationalEuler
public import BSDQuadraticEuler

/-! Good Euler factors of an arbitrary integral Weierstrass equation over the rationals. -/

@[expose] public section

namespace BSD

open IsDedekindDomain NumberField WeierstrassCurve

variable (W : WeierstrassCurve ℤ)

noncomputable def integralTrace (p : ℕ) : ℤ :=
  (p : ℤ) + 1 - (Nat.card (W.map (Int.castRingHom (ZMod p))).toAffine.Point : ℤ)

noncomputable def integralEuler (p : ℕ) : Polynomial ℤ :=
  1 - Polynomial.C (integralTrace W p) * Polynomial.X +
    Polynomial.C (p : ℤ) * Polynomial.X ^ 2

private theorem integral_map {R S : Type*} [CommRing R] [CommRing S] (g : R →+* S) :
    (W.map (Int.castRingHom R)).map g = W.map (Int.castRingHom S) := by
  rw [map_map, Subsingleton.elim (g.comp (Int.castRingHom R)) (Int.castRingHom S)]

/-- Even when the chosen integral model is not globally minimal, its point count
computes the local polynomial at each prime not dividing its discriminant. -/
theorem integral_local_polynomial {p : ℕ} (hp : p.Prime) (good : ¬ (p : ℤ) ∣ W.Δ) :
    let v : HeightOneSpectrum (𝓞 ℚ) := Rat.HeightOneSpectrum.primesEquiv.symm ⟨p, hp⟩
    ((W.map (Int.castRingHom ℚ)).baseChange (v.adicCompletion ℚ)).localPolynomial (v.adicCompletionIntegers ℚ) =
      integralEuler W p := by
  let v : HeightOneSpectrum (𝓞 ℚ) := Rat.HeightOneSpectrum.primesEquiv.symm ⟨p, hp⟩
  let R := v.adicCompletionIntegers ℚ
  let K := v.adicCompletion ℚ
  let A := W.map (Int.castRingHom R)
  let : Fact p.Prime := ⟨hp⟩
  have hv : Rat.HeightOneSpectrum.natGenerator v = p :=
    congrArg Subtype.val (Rat.HeightOneSpectrum.primesEquiv.apply_symm_apply ⟨p, hp⟩)
  let e := (rationalPlaceResidueEquiv v).trans (ZMod.ringEquivCongr hv)
  have hModel : (A.map (IsLocalRing.residue R)).map e.toRingHom = W.map (Int.castRingHom (ZMod p)) := by
    rw [integral_map, integral_map]
  have hDelta : (W.map (Int.castRingHom (ZMod p))).Δ ≠ 0 := by
    rw [map_Δ, Int.coe_castRingHom]
    exact fun h => good ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp h)
  have hSmooth : IsLocalRing.residue R A.Δ ≠ 0 := by
    intro h
    apply hDelta
    rw [← hModel, map_Δ, map_Δ, h, map_zero]
  obtain ⟨hGood, C, hChange⟩ := goodReduction_and_change_of_smooth_model (K := K) A hSmooth
  have hBase : A.baseChange K = (W.map (Int.castRingHom ℚ)).baseChange K := by
    change A.map (algebraMap R K) = (W.map (Int.castRingHom ℚ)).map (algebraMap ℚ K)
    rw [integral_map, integral_map]
  let B := ((A.baseChange K).minimal R).reduction R
  have hB : B.map e.toRingHom = C.map e.toRingHom • W.map (Int.castRingHom (ZMod p)) := by
    rw [show B = C • A.map (IsLocalRing.residue R) from hChange.symm,
      ← map_variableChange, hModel]
  have hCard : Nat.card B.toAffine.Point = Nat.card (W.map (Int.castRingHom (ZMod p))).toAffine.Point := by
    let ePoints := (e.toEquiv.prodCongr e.toEquiv).subtypeEquiv
      (p := fun xy => B.toAffine.Nonsingular xy.1 xy.2)
      (q := fun xy => (B.map e.toRingHom).toAffine.Nonsingular xy.1 xy.2)
      (fun xy => (B.toAffine.map_nonsingular (f := e.toRingHom) e.injective xy.1 xy.2).symm)
    calc
      _ = Nat.card (B.map e.toRingHom).toAffine.Point := Nat.card_congr
        (B.toAffine.nonsingularPointEquiv.trans
          (ePoints.optionCongr.trans (B.map e.toRingHom).toAffine.nonsingularPointEquiv.symm))
      _ = _ := by rw [hB, affinePoint_card_variableChange _ hDelta]
  have hResidue : Nat.card (IsLocalRing.ResidueField R) = p := (rationalPlaceResidueCard v).trans hv
  change ((W.map (Int.castRingHom ℚ)).baseChange K).localPolynomial R = integralEuler W p
  rw [← hBase, localPolynomial, ite_eq_left hGood]
  change 1 - Polynomial.C ((Nat.card (IsLocalRing.ResidueField R) : ℤ) + 1 -
    (Nat.card B.toAffine.Point : ℤ)) * Polynomial.X +
      Polynomial.C (Nat.card (IsLocalRing.ResidueField R) : ℤ) * Polynomial.X ^ 2 = _
  rw [hCard, hResidue]
  rfl

/-- The actual Dirichlet coefficients at all powers of a good prime are
the coefficients of the inverse of the polynomial from the explicit point count. -/
theorem integral_coeff_prime_power {p : ℕ} (hp : p.Prime) (good : ¬ (p : ℤ) ∣ W.Δ) (j : ℕ) :
    (W.map (Int.castRingHom ℚ)).LFunction (p ^ j) = PowerSeries.coeff j
      (PowerSeries.invOfUnit (integralEuler W p).toPowerSeries 1) := by
  have h := rationalLFunction_apply_prime_pow (W.map (Int.castRingHom ℚ)) ⟨p, hp⟩ j
  rw [h, localPowerSeries, integral_local_polynomial W hp good]

#print axioms integral_local_polynomial
#print axioms integral_coeff_prime_power

end BSD
