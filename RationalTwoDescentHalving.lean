module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import TwoDescentHalving
import Mathlib.Tactic.LinearCombination

/-!
# From a halving certificate to the rational point group

Complete the square in a general rational Weierstrass equation. The
polynomial certificate yields an actual point whose double is the input.
-/

@[expose] public section

namespace BSD.TwoDescent

open Polynomial WeierstrassCurve WeierstrassCurve.Affine

variable (W : WeierstrassCurve.Affine ℚ)

def completedY (x y : ℚ) : ℚ := y + (W.a₁ * x + W.a₃) / 2

def completedA : ℚ := W.a₂ + W.a₁ ^ 2 / 4

def completedB : ℚ := W.a₄ + W.a₁ * W.a₃ / 2

def completedC : ℚ := W.a₆ + W.a₃ ^ 2 / 4

theorem equation_iff_completed (x y : ℚ) : W.Equation x y ↔
    completedY W x y ^ 2 = x ^ 3 + completedA W * x ^ 2 + completedB W * x + completedC W := by
  rw [W.equation_iff]
  unfold completedY completedA completedB completedC
  constructor <;> intro h <;> linear_combination h

/-- A certificate from the two cubic norm polynomials gives a rational half. -/
theorem exists_half_of_polynomial_certificate [W.IsElliptic] {x y s₁ s₂ : ℚ}
    (hP : W.Nonsingular x y)
    (h : (X ^ 3 + C s₁ * X ^ 2 + C s₂ * X - C (completedY W x y)) *
          (X ^ 3 - C s₁ * X ^ 2 + C s₂ * X + C (completedY W x y)) =
        -((C x - X ^ 2) ^ 3 + C (completedA W) * (C x - X ^ 2) ^ 2 +
          C (completedB W) * (C x - X ^ 2) + C (completedC W))) :
    ∃ Q : W.Point, Q + Q = Point.some x y hP := by
  obtain ⟨hs₁, hs₂⟩ := halving_coefficients h
  obtain ⟨hEq, hDeriv, hX, hY⟩ :=
    halving_coordinates ((equation_iff_completed W x y).1 hP.1) hs₁ hs₂
  let u := x + s₂
  let v := -completedY W x y - s₁ * s₂
  let m := -s₁
  let qy := v - (W.a₁ * u + W.a₃) / 2
  change v ^ 2 = u ^ 3 + completedA W * u ^ 2 + completedB W * u + completedC W at hEq
  change m * (2 * v) = 3 * u ^ 2 + 2 * completedA W * u + completedB W at hDeriv
  change m ^ 2 - completedA W - 2 * u = x at hX
  change -(v + m * (x - u)) = completedY W x y at hY
  have hQ : W.Nonsingular u qy := by
    apply (W.equation_iff_nonsingular).1
    apply (equation_iff_completed W u qy).2
    have hc : completedY W u qy = v := by
      dsimp only [completedY, qy]
      exact sub_add_cancel _ _
    rwa [hc]
  have htangent : (m - W.a₁ / 2) * (qy - W.negY u qy) =
      3 * u ^ 2 + 2 * W.a₂ * u + W.a₄ - W.a₁ * qy := by
    simp only [negY, qy, completedA, completedB] at hDeriv ⊢
    linear_combination hDeriv
  have hvertical : qy ≠ W.negY u qy := by
    intro heq
    have hx := (W.nonsingular_iff u qy).1 hQ |>.2
    rw [sub_eq_zero.mpr heq, mul_zero] at htangent
    exact hx.elim (fun hne => hne (sub_eq_zero.mp htangent.symm).symm) (fun hne => hne heq)
  have hslope : W.slope u u qy qy = m - W.a₁ / 2 := by
    rw [W.slope_of_Y_ne rfl hvertical, div_eq_iff (sub_ne_zero.mpr hvertical)]
    exact htangent.symm
  have hsumX : W.addX u u (W.slope u u qy qy) = x := by
    rw [addX, hslope]
    unfold completedA at hX
    linear_combination hX
  have hsumY : W.addY u u qy (W.slope u u qy qy) = y := by
    rw [addY, negAddY, hsumX, hslope, negY]
    simp only [qy, completedY] at hY ⊢
    linear_combination hY
  refine ⟨Point.some u qy hQ, ?_⟩
  rw [Point.add_self_of_Y_ne hvertical, Point.some.injEq]
  exact ⟨hsumX, hsumY⟩

#print axioms equation_iff_completed
#print axioms exists_half_of_polynomial_certificate

end BSD.TwoDescent
