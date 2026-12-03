module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Formula
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The square from a secant or tangent in rational 2-descent

Evaluate Mathlib's factorization of the intersection polynomial at a root of
the 2-torsion polynomial. The product of the three x-coordinate differences
is the square of the completed y-coordinate of the line at that root.
-/

@[expose] public section

namespace BSD.TwoDescent

open Polynomial WeierstrassCurve WeierstrassCurve.Affine

variable (W : WeierstrassCurve.Affine ℚ)
variable {K : Type*} [Field K] [CharZero K] [Algebra ℚ K]

/-- The three x-coordinate differences from a 2-torsion root have square product.
The two points may coincide, in which case the slope is that of the tangent. -/
theorem chord_product_eq_square (α : K)
    (hα : ((W.map (algebraMap ℚ K)).twoTorsionPolynomial.toPoly).eval α = 0)
    {x₁ x₂ y₁ y₂ : ℚ} (h₁ : W.Equation x₁ y₁) (h₂ : W.Equation x₂ y₂)
    (hxy : ¬ (x₁ = x₂ ∧ y₁ = W.negY x₂ y₂)) :
    ∃ z : K, (algebraMap ℚ K x₁ - α) * (algebraMap ℚ K x₂ - α) *
      (algebraMap ℚ K (W.addX x₁ x₂ (W.slope x₁ x₂ y₁ y₂)) - α) = z ^ 2 := by
  let f := algebraMap ℚ K
  let s := W.slope x₁ x₂ y₁ y₂
  let W_K := W.map f
  let L := (linePolynomial (f x₁) (f y₁) (f s)).eval α
  change W_K.twoTorsionPolynomial.toPoly.eval α = 0 at hα
  refine ⟨L + (W_K.a₁ * α + W_K.a₃) / 2, ?_⟩
  have hline : (W.addPolynomial x₁ y₁ s).eval₂ f α =
      (L + (W_K.a₁ * α + W_K.a₃) / 2) ^ 2 := by
    rw [eval₂_eq_eval_map, ← W.map_addPolynomial]
    change ((W_K.addPolynomial (f x₁) (f y₁) (f s)).eval α) = _
    simp only [addPolynomial, WeierstrassCurve.Affine.polynomial,
      eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_C]
    rw [eval_toPoly_twoTorsionPolynomial, b₂, b₄, b₆] at hα
    change L ^ 2 + (W_K.a₁ * α + W_K.a₃) * L -
      (α ^ 3 + W_K.a₂ * α ^ 2 + W_K.a₄ * α + W_K.a₆) = _
    linear_combination -(1 / 4) * hα
  have hfactor := congrArg (fun p : ℚ[X] => p.eval₂ f α) (W.addPolynomial_slope h₁ h₂ hxy)
  change (W.addPolynomial x₁ y₁ s).eval₂ f α =
    (-((X - C x₁) * (X - C x₂) * (X - C (W.addX x₁ x₂ s)))).eval₂ f α at hfactor
  simp only [eval₂_neg, eval₂_mul, eval₂_sub, eval₂_X, eval₂_C] at hfactor
  rw [← hline, hfactor]
  change (f x₁ - α) * (f x₂ - α) * (f (W.addX x₁ x₂ s) - α) = _
  ring

#print axioms chord_product_eq_square

end BSD.TwoDescent
