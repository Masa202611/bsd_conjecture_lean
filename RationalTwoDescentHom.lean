module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import RationalTwoDescentChord
public import TwoDescentSquareClasses

/-!
# The map from rational points to square classes

Given a nonrational 2-torsion x-coordinate in a field extension of ℚ,
the square class of `x - α` respects the addition on Mathlib's rational points.
-/

@[expose] public section

namespace BSD.TwoDescent

open Polynomial WeierstrassCurve WeierstrassCurve.Affine

variable {K : Type*} [Field K] [Algebra ℚ K]

/-- The unit represented by a rational x-coordinate and its difference from α. -/
noncomputable def coordinateUnit (α : K) (hn : ∀ x : ℚ, algebraMap ℚ K x ≠ α)
    (x : ℚ) : Kˣ :=
  Units.mk0 (algebraMap ℚ K x - α) (sub_ne_zero.mpr (hn x))

@[simp] theorem coe_coordinateUnit (α : K) (hn : ∀ x : ℚ, algebraMap ℚ K x ≠ α) (x : ℚ) :
    (coordinateUnit α hn x : K) = algebraMap ℚ K x - α := rfl

variable (W : WeierstrassCurve.Affine ℚ)
variable (α : K) (hn : ∀ x : ℚ, algebraMap ℚ K x ≠ α)

/-- Send the point at infinity to 1 and an affine point to the class of `x - α`. -/
noncomputable def pointSquareClass : W.Point → SquareClasses Kˣ
  | .zero => 1
  | .some x _ _ => squareClass Kˣ (coordinateUnit α hn x)

@[simp] theorem pointSquareClass_zero : pointSquareClass W α hn 0 = 1 := rfl

variable [CharZero K]
variable (hα : ((W.map (algebraMap ℚ K)).twoTorsionPolynomial.toPoly).eval α = 0)
include hα

/-- The square class of the sum is the product of the classes. -/
theorem pointSquareClass_add (P Q : W.Point) :
    pointSquareClass W α hn (P + Q) = pointSquareClass W α hn P * pointSquareClass W α hn Q := by
  cases P with
  | zero =>
    change pointSquareClass W α hn (0 + Q) = 1 * pointSquareClass W α hn Q
    rw [zero_add, one_mul]
  | some x₁ y₁ h₁ =>
    cases Q with
    | zero =>
      change pointSquareClass W α hn (Point.some x₁ y₁ h₁ + 0) =
        pointSquareClass W α hn (Point.some x₁ y₁ h₁) * 1
      rw [add_zero, mul_one]
    | some x₂ y₂ h₂ =>
      by_cases hxy : x₁ = x₂ ∧ y₁ = W.negY x₂ y₂
      · rw [Point.add_of_Y_eq hxy.1 hxy.2]
        change 1 = squareClass Kˣ (coordinateUnit α hn x₁) *
          squareClass Kˣ (coordinateUnit α hn x₂)
        rw [hxy.1, ← pow_two, squareClass_pow_two]
      · rw [Point.add_some hxy]
        change squareClass Kˣ (coordinateUnit α hn (W.addX x₁ x₂ (W.slope x₁ x₂ y₁ y₂))) =
          squareClass Kˣ (coordinateUnit α hn x₁) * squareClass Kˣ (coordinateUnit α hn x₂)
        obtain ⟨z, hz⟩ := chord_product_eq_square W α hα h₁.1 h₂.1 hxy
        apply squareClass_third_of_product_eq_one
        apply squareClass_units_eq_one_of_coe_eq_sq _ (z := z)
        simpa only [Units.val_mul, coe_coordinateUnit] using hz

/-- The descent homomorphism, with the rational point group written multiplicatively. -/
noncomputable def pointSquareClassHom : Multiplicative W.Point →* SquareClasses Kˣ where
  toFun P := pointSquareClass W α hn P.toAdd
  map_one' := pointSquareClass_zero W α hn
  map_mul' P Q := pointSquareClass_add W α hn hα P.toAdd Q.toAdd

/-- Every doubled rational point belongs to the kernel of the descent homomorphism. -/
theorem pointSquareClass_double (P : W.Point) : pointSquareClass W α hn (P + P) = 1 := by
  rw [pointSquareClass_add W α hn hα, ← pow_two, squareClass_pow_two]

/-- The homomorphism induced on the quotient of the point group by its doubles. -/
noncomputable def pointSquareClassOnQuotient :
    SquareClasses (Multiplicative W.Point) →* SquareClasses Kˣ :=
  QuotientGroup.lift _ (pointSquareClassHom W α hn hα) (by
    intro P hP
    obtain ⟨Q, rfl⟩ := MonoidHom.mem_range.mp hP
    change pointSquareClassHom W α hn hα (Q ^ 2) = 1
    rw [map_pow, squareClass_pow_two])

@[simp] theorem pointSquareClassOnQuotient_mk (P : Multiplicative W.Point) :
    pointSquareClassOnQuotient W α hn hα (squareClass (Multiplicative W.Point) P) =
      pointSquareClassHom W α hn hα P :=
  rfl

#print axioms pointSquareClass_add
#print axioms pointSquareClassHom
#print axioms pointSquareClass_double
#print axioms pointSquareClassOnQuotient_mk

end BSD.TwoDescent
