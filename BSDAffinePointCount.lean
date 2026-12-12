module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Tactic.Ring

/-! Point counts of smooth Weierstrass equations under changes of coordinates. -/

@[expose] public section

namespace BSD

open WeierstrassCurve

private def changedCoordinates {F : Type*} [Field F] (C : VariableChange F) :
    F × F ≃ F × F :=
  let translate : F × F ≃ F × F :=
    { toFun := fun p => (p.1 - C.r, p.2 - C.s * (p.1 - C.r) - C.t)
      invFun := fun p => (p.1 + C.r, p.2 + C.t + C.s * p.1)
      left_inv := fun p => Prod.ext (by simp) (by ring)
      right_inv := fun p => Prod.ext (by simp) (by simp) }
  translate.trans ((Units.mulLeft (C.u⁻¹ ^ 2)).prodCongr (Units.mulLeft (C.u⁻¹ ^ 3)))

private theorem changedCoordinates_apply {F : Type*} [Field F] (C : VariableChange F) (x y : F) :
    changedCoordinates C (x, y) =
      ((↑(C.u⁻¹) : F) ^ 2 * (x - C.r), (↑(C.u⁻¹) : F) ^ 3 * (y - C.s * (x - C.r) - C.t)) := rfl

private theorem equation_iff_changedCoordinates {F : Type*} [Field F]
    (W : WeierstrassCurve F) (C : VariableChange F) (p : F × F) :
    W.toAffine.Equation p.1 p.2 ↔ (C • W).toAffine.Equation
      (changedCoordinates C p).1 (changedCoordinates C p).2 := by
  rcases p with ⟨x, y⟩
  rw [changedCoordinates_apply, Affine.equation_iff', Affine.equation_iff']
  let u : F := ↑(C.u⁻¹)
  change y ^ 2 + W.a₁ * x * y + W.a₃ * y - (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆) = 0 ↔
    (u ^ 3 * (y - C.s * (x - C.r) - C.t)) ^ 2 +
      (C • W).a₁ * (u ^ 2 * (x - C.r)) * (u ^ 3 * (y - C.s * (x - C.r) - C.t)) +
      (C • W).a₃ * (u ^ 3 * (y - C.s * (x - C.r) - C.t)) -
      ((u ^ 2 * (x - C.r)) ^ 3 + (C • W).a₂ * (u ^ 2 * (x - C.r)) ^ 2 +
        (C • W).a₄ * (u ^ 2 * (x - C.r)) + (C • W).a₆) = 0
  rw [variableChange_a₁, variableChange_a₂, variableChange_a₃, variableChange_a₄,
    variableChange_a₆]
  have h := mul_eq_zero_iff_left ((pow_ne_zero 6 C.u⁻¹.ne_zero) : u ^ 6 ≠ 0)
    (b := y ^ 2 + W.a₁ * x * y + W.a₃ * y - (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆))
  convert h.symm using 2
  unfold u
  ring

/-- Two smooth equations related by a Weierstrass variable change have the
same point count, including the point at infinity. -/
theorem affinePoint_card_variableChange {F : Type*} [Field F]
    (W : WeierstrassCurve F) (hW : W.Δ ≠ 0) (C : VariableChange F) :
    Nat.card (C • W).toAffine.Point = Nat.card W.toAffine.Point := by
  have hC : (C • W).Δ ≠ 0 := by
    rw [variableChange_Δ]
    exact mul_ne_zero (pow_ne_zero _ C.u⁻¹.ne_zero) hW
  let e := (changedCoordinates C).subtypeEquiv
    (p := fun xy => W.toAffine.Nonsingular xy.1 xy.2)
    (q := fun xy => (C • W).toAffine.Nonsingular xy.1 xy.2) (fun p =>
    (W.toAffine.equation_iff_nonsingular_of_Δ_ne_zero hW).symm.trans
      ((equation_iff_changedCoordinates W C p).trans
        ((C • W).toAffine.equation_iff_nonsingular_of_Δ_ne_zero hC)))
  exact (Nat.card_congr (W.toAffine.nonsingularPointEquiv.trans
    (e.optionCongr.trans (C • W).toAffine.nonsingularPointEquiv.symm))).symm

#print axioms affinePoint_card_variableChange

end BSD
