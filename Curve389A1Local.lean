module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.NormNum

/-! The point-count input for the eigenvalue in `T₂ + 2` at level 389. -/

@[expose] public section

namespace BSD.Curve389A1

/-- The model `y² + y = x³ + x² - 2x`. -/
def model (R : Type*) [CommRing R] : WeierstrassCurve R :=
  ⟨0, 1, 1, -2, 0⟩

theorem discriminant : (model ℤ).Δ = 389 := by
  norm_num [model, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]

theorem pointCount_two : Nat.card (model (ZMod 2)).toAffine.Point = 5 := by
  have hDisc : (model (ZMod 2)).Δ ≠ 0 := by decide
  have hEquation : ∀ x y : ZMod 2, y ^ 2 + y = x ^ 3 + x ^ 2 - 2 * x := by decide
  have hAll (xy : ZMod 2 × ZMod 2) : (model (ZMod 2)).toAffine.Nonsingular xy.1 xy.2 := by
    apply ((model (ZMod 2)).toAffine.equation_iff_nonsingular_of_Δ_ne_zero hDisc).mp
    apply ((model (ZMod 2)).toAffine.equation_iff xy.1 xy.2).mpr
    simpa [model, sub_eq_add_neg] using hEquation xy.1 xy.2
  calc
    _ = Nat.card (Option (ZMod 2 × ZMod 2)) := Nat.card_congr
      ((model (ZMod 2)).toAffine.nonsingularPointEquiv.trans (Equiv.subtypeUnivEquiv hAll).optionCongr)
    _ = 5 := by rw [Nat.card_eq_fintype_card]; decide

/-- The coefficient at the good prime 2 from the curve's point count. -/
theorem pointTrace_two : (2 : ℤ) + 1 - (Nat.card (model (ZMod 2)).toAffine.Point : ℤ) = -2 := by
  norm_num [pointCount_two]

#print axioms discriminant
#print axioms pointCount_two
#print axioms pointTrace_two

end BSD.Curve389A1
