module

public import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# A polynomial certificate for halving a point

The coefficients of the norm identity give two equations for the candidate
half. Those equations prove that the candidate lies on the cubic and that
its tangent meets the cubic at the negative of the original point.
-/

@[expose] public section

namespace BSD.TwoDescent

open Polynomial

variable {F : Type*} [CommRing F]

/-- The fourth and second coefficients of the norm factorization. -/
theorem halving_coefficients {a b c x y s₁ s₂ : F}
    (h : (X ^ 3 + C s₁ * X ^ 2 + C s₂ * X - C y) *
          (X ^ 3 - C s₁ * X ^ 2 + C s₂ * X + C y) =
        -((C x - X ^ 2) ^ 3 + C a * (C x - X ^ 2) ^ 2 + C b * (C x - X ^ 2) + C c)) :
    s₁ ^ 2 = 3 * x + a + 2 * s₂ ∧ s₂ ^ 2 + 2 * s₁ * y = 3 * x ^ 2 + 2 * a * x + b := by
  have hleft : (X ^ 3 + C s₁ * X ^ 2 + C s₂ * X - C y) *
        (X ^ 3 - C s₁ * X ^ 2 + C s₂ * X + C y) =
      (X ^ 6 : F[X]) + C (2 * s₂ - s₁ ^ 2) * X ^ 4 +
        C (s₂ ^ 2 + 2 * s₁ * y) * X ^ 2 + C (-(y ^ 2)) := by
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat]
    ring
  have hright : -((C x - X ^ 2) ^ 3 + C a * (C x - X ^ 2) ^ 2 + C b * (C x - X ^ 2) + C c) =
      (X ^ 6 : F[X]) + C (-(3 * x + a)) * X ^ 4 +
        C (3 * x ^ 2 + 2 * a * x + b) * X ^ 2 + C (-(x ^ 3 + a * x ^ 2 + b * x + c)) := by
    simp only [map_add, map_mul, map_pow, map_neg, map_ofNat]
    ring
  rw [hleft, hright] at h
  have h₄ := congrArg (fun p : F[X] => p.coeff 4) h
  have h₂ := congrArg (fun p : F[X] => p.coeff 2) h
  norm_num only [coeff_add, coeff_C_mul_X_pow, coeff_X_pow, coeff_C,
    ite_true, ite_false, add_zero, zero_add] at h₄ h₂
  exact ⟨by linear_combination -h₄, h₂⟩

/-- The candidate `(x + s₂, -y - s₁ * s₂)` lies on the curve, has tangent
direction of slope `-s₁`, and the duplication formula returns `(x,y)`. -/
theorem halving_coordinates {a b c x y s₁ s₂ : F}
    (hP : y ^ 2 = x ^ 3 + a * x ^ 2 + b * x + c)
    (h₁ : s₁ ^ 2 = 3 * x + a + 2 * s₂)
    (h₂ : s₂ ^ 2 + 2 * s₁ * y = 3 * x ^ 2 + 2 * a * x + b) :
    let u := x + s₂
    let v := -y - s₁ * s₂
    let m := -s₁
    v ^ 2 = u ^ 3 + a * u ^ 2 + b * u + c ∧
      m * (2 * v) = 3 * u ^ 2 + 2 * a * u + b ∧
      m ^ 2 - a - 2 * u = x ∧ -(v + m * (x - u)) = y := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination hP + s₂ * h₂ + s₂ ^ 2 * h₁
  · linear_combination h₂ + (2 * s₂) * h₁
  · linear_combination h₁
  · ring

#print axioms halving_coefficients
#print axioms halving_coordinates

end BSD.TwoDescent
