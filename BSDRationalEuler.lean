module

public import BSDEllipticEuler
public import Mathlib.NumberTheory.Padics.HeightOneSpectrum
public import Mathlib.NumberTheory.Padics.RingHoms

/-! The coefficient of a rational elliptic curve at a prime power is the
corresponding coefficient of its local power series. -/

@[expose] public section

namespace BSD

open ArithmeticFunction IsDedekindDomain NumberField

/-- The residue field of the completion at a rational prime is the field
of integers modulo that prime. -/
noncomputable def rationalPlaceResidueEquiv (v : HeightOneSpectrum (𝓞 ℚ)) :
    IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ) ≃+*
      ZMod (Rat.HeightOneSpectrum.natGenerator v) := by
  letI : Fact (Nat.Prime (Rat.HeightOneSpectrum.primesEquiv v : ℕ)) :=
    ⟨(Rat.HeightOneSpectrum.primesEquiv v).property⟩
  exact (IsLocalRing.ResidueField.mapEquiv
    (Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v).toRingEquiv).trans
      (PadicInt.residueField (p := (Rat.HeightOneSpectrum.primesEquiv v : ℕ)))

/-- Its cardinality is the underlying rational prime. -/
theorem rationalPlaceResidueCard (v : HeightOneSpectrum (𝓞 ℚ)) :
    Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) =
      Rat.HeightOneSpectrum.natGenerator v := by
  let : NeZero (Rat.HeightOneSpectrum.natGenerator v) :=
    ⟨(Rat.HeightOneSpectrum.prime_natGenerator v).ne_zero⟩
  exact (Nat.card_congr (rationalPlaceResidueEquiv v).toEquiv).trans (by
    rw [Nat.card_eq_fintype_card, ZMod.card])

/-- Rational prime powers isolate exactly one local factor in the formal
Dirichlet series of a Weierstrass curve. -/
theorem rationalLFunction_apply_prime_pow (W : WeierstrassCurve ℚ)
    (p : Nat.Primes) (j : ℕ) :
    W.LFunction ((p : ℕ) ^ j) =
      PowerSeries.coeff j ((W.baseChange (((Rat.HeightOneSpectrum.primesEquiv
        (R := 𝓞 ℚ)).symm p).adicCompletion ℚ)).localPowerSeries
          (((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm p).adicCompletionIntegers ℚ)) := by
  let e : HeightOneSpectrum (𝓞 ℚ) ≃ Nat.Primes := Rat.HeightOneSpectrum.primesEquiv
  let v₀ := e.symm p
  let q (v : HeightOneSpectrum (𝓞 ℚ)) :=
    Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))
  let P (v : HeightOneSpectrum (𝓞 ℚ)) :=
    (W.baseChange (v.adicCompletion ℚ)).localPowerSeries (v.adicCompletionIntegers ℚ)
  have hq (v : HeightOneSpectrum (𝓞 ℚ)) : q v = (e v : ℕ) := rationalPlaceResidueCard v
  let : Northcott q := ⟨fun b =>
    ((Set.finite_Iic b).preimage (f := fun v => (e v : ℕ))
      (Subtype.val_injective.comp e.injective).injOn).subset fun v hv => by
        change (e v : ℕ) ≤ b
        exact (hq v) ▸ hv⟩
  have hBase : q v₀ = (p : ℕ) := (hq v₀).trans (congrArg Subtype.val (e.apply_symm_apply p))
  have hLarge (v : HeightOneSpectrum (𝓞 ℚ)) : 1 < q v := (hq v).symm ▸ (e v).property.one_lt
  have hOther (v : HeightOneSpectrum (𝓞 ℚ)) (hv : v ≠ v₀) : ¬q v ∣ (p : ℕ) ^ j := by
    intro hDiv
    have hPrime := (e v).property
    have hd : (e v : ℕ) ∣ (p : ℕ) ^ j := (hq v) ▸ hDiv
    have he : (e v : ℕ) = (p : ℕ) :=
      (Nat.prime_dvd_prime_iff_eq hPrime p.property).mp (hPrime.dvd_of_dvd_pow hd)
    exact hv (e.injective ((Subtype.ext he).trans (e.apply_symm_apply p).symm))
  exact eulerProduct_coeff_at_pow_of_unique_base q P
    (fun v => (W.baseChange (v.adicCompletion ℚ)).localPowerSeries_constantCoeff _) v₀
    p.property.one_lt hBase hLarge j hOther

#print axioms rationalPlaceResidueEquiv
#print axioms rationalPlaceResidueCard
#print axioms rationalLFunction_apply_prime_pow

end BSD
