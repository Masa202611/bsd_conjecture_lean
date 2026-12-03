module

public import ElevenA1Local
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# A smaller cubic for the 2-torsion coordinates of 11a1

The two quadratic expressions in this file give inverse maps between roots
of the small cubic and roots of Mathlib's 2-torsion polynomial for 11a1.
This is the change of generator used on the algebraic side of a descent.
-/

@[expose] public section

namespace BSD.ElevenA1

/-- A monic cubic for the same 2-torsion root coordinates. -/
def descentCubic (R : Type*) [CommRing R] : Cubic R :=
  ⟨1, -2, 0, 2⟩

theorem descentCubic_discriminant : (descentCubic ℤ).discr = -44 := by
  norm_num [descentCubic, Cubic.discr]

theorem eval_descentCubic {R : Type*} [CommRing R] (t : R) :
    (descentCubic R).toPoly.eval t = t ^ 3 - 2 * t ^ 2 + 2 := by
  simp only [descentCubic, Cubic.toPoly, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  ring

theorem eval_model_twoTorsion {R : Type*} [CommRing R] (x : R) :
    (model R).twoTorsionPolynomial.toPoly.eval x = 4 * x ^ 3 - 4 * x ^ 2 - 40 * x - 79 := by
  rw [WeierstrassCurve.eval_toPoly_twoTorsionPolynomial]
  simp only [model, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆]
  ring

section Field

variable {K : Type*} [Field K] [CharZero K]

/-- Recover the original x-coordinate from a root of the small cubic. -/
def xOfDescentRoot (t : K) : K :=
  2 * t ^ 2 - (7 / 2) * t

/-- Recover the small cubic's root from the original x-coordinate. -/
def descentRootOfX (x : K) : K :=
  (192 + 2 * x - 16 * x ^ 2) / 121

/-- The coordinate changes are inverse on the two cubic root sets. -/
def descentCubicRootEquiv (K : Type*) [Field K] [CharZero K] :
    {t : K // (descentCubic K).toPoly.eval t = 0} ≃
      {x : K // (model K).twoTorsionPolynomial.toPoly.eval x = 0} where
  toFun t := by
    refine ⟨xOfDescentRoot t.val, ?_⟩
    have ht := t.property
    rw [eval_descentCubic] at ht
    rw [eval_model_twoTorsion]
    unfold xOfDescentRoot
    linear_combination
      (32 * t.val ^ 3 - 104 * t.val ^ 2 + 70 * t.val - 79 / 2) * ht
  invFun x := by
    refine ⟨descentRootOfX x.val, ?_⟩
    have hx := x.property
    rw [eval_model_twoTorsion] at hx
    rw [eval_descentCubic]
    unfold descentRootOfX
    linear_combination
      ((-1024 * x.val ^ 3 - 640 * x.val ^ 2 + 10448 * x.val - 21518) / 1771561) * hx
  left_inv t := by
    have ht := t.property
    rw [eval_descentCubic] at ht
    apply Subtype.ext
    change descentRootOfX (xOfDescentRoot t.val) = t.val
    unfold descentRootOfX xOfDescentRoot
    linear_combination ((96 - 64 * t.val) / 121) * ht
  right_inv x := by
    have hx := x.property
    rw [eval_model_twoTorsion] at hx
    apply Subtype.ext
    change xOfDescentRoot (descentRootOfX x.val) = x.val
    unfold descentRootOfX xOfDescentRoot
    linear_combination ((96 + 128 * x.val) / 14641) * hx

end Field

open Polynomial in
/-- In characteristic two, 1-X cannot be a square even after reduction modulo X³. -/
theorem one_sub_X_not_square_mod_X_cube (f : (ZMod 2)[X]) :
    ¬ X ^ 3 ∣ f ^ 2 - (1 - X) := by
  rintro ⟨g, hg⟩
  have htwo : (2 : ZMod 2) = 0 := by decide
  have h := congrArg (fun p : (ZMod 2)[X] => p.derivative.eval 0) hg
  simp [derivative_sub, derivative_pow, derivative_mul, htwo] at h

#print axioms descentCubic_discriminant
#print axioms descentCubicRootEquiv
#print axioms one_sub_X_not_square_mod_X_cube

end BSD.ElevenA1
