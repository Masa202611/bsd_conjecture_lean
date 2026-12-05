module

public import Mathlib.AlgebraicGeometry.EllipticCurve.LFunction
public import BSDEulerFactor
import Mathlib.FieldTheory.Finite.Basic

/-! Arithmetic properties of the formal Dirichlet series of a Weierstrass curve. -/

@[expose] public section

namespace WeierstrassCurve

open ArithmeticFunction IsDedekindDomain NumberField

section LocalField

variable (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] {K : Type*}
  [Field K] [Algebra R K] [IsFractionRing R K] (W : WeierstrassCurve K)

/-- The constant coefficient of the inverse local polynomial is one. -/
theorem localPowerSeries_constantCoeff : (W.localPowerSeries R).constantCoeff = 1 := by
  rw [localPowerSeries, PowerSeries.constantCoeff_invOfUnit]
  rfl

/-- Each local factor has multiplicative Dirichlet coefficients. For a
finite residue field its size is a prime power. With an infinite residue
field the definition specializes to the unit Dirichlet series. -/
theorem localEulerFactor_isMultiplicative : (W.localEulerFactor R).IsMultiplicative := by
  let κ := IsLocalRing.ResidueField R
  by_cases hκ : Finite κ
  · let : Finite κ := hκ
    let : Fintype κ := Fintype.ofFinite κ
    have hCard : IsPrimePow (Nat.card κ) := by
      rw [Nat.card_eq_fintype_card]
      exact FiniteField.isPrimePow_card κ
    exact isMultiplicative_ofPowerSeries_of_isPrimePow _ hCard _ (W.localPowerSeries_constantCoeff R)
  · let : Infinite κ := not_finite_iff_infinite.mp hκ
    have hFactor : W.localEulerFactor R = 1 := by
      simp [localEulerFactor, ofPowerSeries, W.localPowerSeries_constantCoeff R]
    rw [hFactor]
    exact isMultiplicative_one

end LocalField

/-- The coefficients of Mathlib's formal elliptic-curve Dirichlet series
are multiplicative over any number field. -/
theorem LFunction_isMultiplicative {K : Type*} [Field K] [NumberField K]
    (W : WeierstrassCurve K) : W.LFunction.IsMultiplicative := by
  unfold LFunction
  exact isMultiplicative_eulerProduct _
    (fun v => (W.baseChange (v.adicCompletion K)).localEulerFactor_isMultiplicative _)

end WeierstrassCurve

#print axioms WeierstrassCurve.localPowerSeries_constantCoeff
#print axioms WeierstrassCurve.localEulerFactor_isMultiplicative
#print axioms WeierstrassCurve.LFunction_isMultiplicative
