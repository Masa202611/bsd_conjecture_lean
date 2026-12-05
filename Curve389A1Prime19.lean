module

public import Curve389A1Local
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.NormNum

/-! A finite point-count certificate at the first conductor in the local torsion study. -/

@[expose] public section

namespace BSD.Curve389A1

local instance : Fact (Nat.Prime 19) := ⟨by decide⟩

private def affinePredicate (xy : ZMod 19 × ZMod 19) : Prop :=
  xy.2 ^ 2 + xy.2 = xy.1 ^ 3 + xy.1 ^ 2 - 2 * xy.1

/-- The good reduction of `389a1` at 19 has 14 affine points and one point at infinity. -/
theorem pointCount_nineteen : Nat.card (model (ZMod 19)).toAffine.Point = 15 := by
  let : DecidablePred affinePredicate := fun xy => by
    unfold affinePredicate
    infer_instance
  have hDisc : (model (ZMod 19)).Δ ≠ 0 := by decide
  let e : {xy : ZMod 19 × ZMod 19 // (model (ZMod 19)).toAffine.Nonsingular xy.1 xy.2} ≃
      {xy : ZMod 19 × ZMod 19 // affinePredicate xy} :=
    Equiv.subtypeEquivRight fun xy => by
      rw [← (model (ZMod 19)).toAffine.equation_iff_nonsingular_of_Δ_ne_zero hDisc,
        (model (ZMod 19)).toAffine.equation_iff]
      simp [affinePredicate, model, sub_eq_add_neg]
  rw [Nat.card_congr ((model (ZMod 19)).toAffine.nonsingularPointEquiv.trans e.optionCongr),
    Nat.card_eq_fintype_card]
  decide +kernel

/-- The local trace at the first conductor is five. -/
theorem pointTrace_nineteen : (19 : ℤ) + 1 - (Nat.card (model (ZMod 19)).toAffine.Point : ℤ) = 5 := by
  norm_num [pointCount_nineteen]

/-- The integer in the quadratic-extension point-count formula. -/
theorem quadraticPointCountExpression_nineteen : (19 + 1 : ℤ) ^ 2 -
    ((19 : ℤ) + 1 - (Nat.card (model (ZMod 19)).toAffine.Point : ℤ)) ^ 2 = 375 := by
  norm_num [pointCount_nineteen]

/-- Nonsquare test for the quadratic field of discriminant `-11` at 19. -/
theorem minusEleven_nonsquare_at_nineteen : ∀ x : ZMod 19, x ^ 2 ≠ -11 := by
  decide +kernel

#print axioms pointCount_nineteen
#print axioms pointTrace_nineteen
#print axioms quadraticPointCountExpression_nineteen
#print axioms minusEleven_nonsquare_at_nineteen

end BSD.Curve389A1
