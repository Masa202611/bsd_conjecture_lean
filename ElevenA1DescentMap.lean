module

public import ElevenA1DescentField
public import RationalTwoDescentHom

/-!
# The 2-descent homomorphism on 11a1

The cubic field used for the norm calculation also gives the square-class
homomorphism on Mathlib's group of rational points of this model.
-/

@[expose] public section

namespace BSD.ElevenA1

open BSD.TwoDescent
open WeierstrassCurve.Affine

/-- The rational points of the 11a1 model in affine coordinates, with infinity. -/
abbrev RationalPoints := (model ℚ).toAffine.Point

theorem descentAlpha_mapped_root :
    ((model ℚ).toAffine.map (algebraMap ℚ DescentField)).twoTorsionPolynomial.toPoly.eval
      descentAlpha = 0 := by
  change (WeierstrassCurve.map (model ℚ) (algebraMap ℚ DescentField)).twoTorsionPolynomial.toPoly.eval
    descentAlpha = 0
  rw [map_model]
  exact descentAlpha_twoTorsion_root

/-- The square-class homomorphism attached to the 11a1 model. -/
noncomputable def descentMap : Multiplicative RationalPoints →* SquareClasses DescentFieldˣ :=
  pointSquareClassHom (model ℚ).toAffine descentAlpha descentAlpha_not_rational
    descentAlpha_mapped_root

theorem descentMap_affine {x y : ℚ} (h : (model ℚ).toAffine.Nonsingular x y) :
    descentMap (Multiplicative.ofAdd (Point.some x y h)) =
      squareClass DescentFieldˣ (descentRepresentative x) := rfl

theorem descentMap_double (P : RationalPoints) : descentMap (Multiplicative.ofAdd (P + P)) = 1 := by
  change descentMap (Multiplicative.ofAdd P * Multiplicative.ofAdd P) = 1
  rw [map_mul, ← pow_two, squareClass_pow_two]

/-- The 11a1 map on rational points modulo doubles. -/
noncomputable def descentOnQuotient :
    SquareClasses (Multiplicative RationalPoints) →* SquareClasses DescentFieldˣ :=
  pointSquareClassOnQuotient (model ℚ).toAffine descentAlpha descentAlpha_not_rational
    descentAlpha_mapped_root

@[simp] theorem descentOnQuotient_mk (P : Multiplicative RationalPoints) :
    descentOnQuotient (squareClass (Multiplicative RationalPoints) P) = descentMap P :=
  pointSquareClassOnQuotient_mk (model ℚ).toAffine descentAlpha descentAlpha_not_rational
    descentAlpha_mapped_root P

/-- The rational point group of this model has no nonzero 2-torsion. -/
theorem rationalPoint_double_eq_zero_iff (P : RationalPoints) : P + P = 0 ↔ P = 0 := by
  constructor
  · intro h
    cases P with
    | zero => rfl
    | some x y hs =>
      exact (descentTwoTorsionPolynomial_noRoot x
        (Point.isRoot_twoTorsionPolynomial_of_add_self hs h)).elim
  · rintro rfl
    exact zero_add 0

#print axioms descentMap
#print axioms descentMap_affine
#print axioms descentMap_double
#print axioms descentOnQuotient_mk
#print axioms rationalPoint_double_eq_zero_iff

end BSD.ElevenA1
