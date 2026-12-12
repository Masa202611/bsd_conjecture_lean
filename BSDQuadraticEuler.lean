module

public import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.LinearCombination

/-! Coefficients of the reciprocal of a quadratic Euler polynomial. -/

@[expose] public section

namespace BSD

open PowerSeries

/-- The inverse of `1 - a X + b X²` starts with `1, a` and satisfies
the second-order recurrence determined by `a` and `b`. -/
theorem quadraticEuler_coefficients {R : Type*} [CommRing R] (a b : R) :
    let P : PowerSeries R := invOfUnit (1 - C a * X + C b * X ^ 2) 1
    coeff 0 P = 1 ∧ coeff 1 P = a ∧
      ∀ j : ℕ, coeff (j + 2) P = a * coeff (j + 1) P - b * coeff j P := by
  let P : PowerSeries R := invOfUnit (1 - C a * X + C b * X ^ 2) 1
  have hP : P * (1 - C a * X + C b * X ^ 2) = 1 :=
    invOfUnit_mul _ 1 (by simp)
  have hZero : coeff 0 P = 1 := by simp [P, coeff_zero_eq_constantCoeff_apply]
  have hExpand : P * (1 - C a * X + C b * X ^ 2) =
      P - (P * C a) * X + (P * C b) * X ^ 2 := by
    simp only [mul_add, mul_sub, mul_one, mul_assoc]
  rw [hExpand] at hP
  refine ⟨hZero, ?_, fun j => ?_⟩
  · have h := congrArg (coeff (R := R) 1) hP
    have hDegree : coeff 1 ((P * C b) * X ^ 2) = 0 := by
      rw [pow_succ, pow_one, ← mul_assoc, coeff_succ_mul_X 0, coeff_zero_mul_X]
    simp only [map_add, map_sub, coeff_succ_mul_X 0, hDegree, coeff_mul_C,
      hZero, one_mul, add_zero, coeff_one, Nat.one_ne_zero, ite_false] at h
    exact sub_eq_zero.mp h
  · have h := congrArg (coeff (R := R) (j + 2)) hP
    simp only [map_add, map_sub, coeff_succ_mul_X (j + 1), coeff_mul_X_pow,
      coeff_mul_C, coeff_one, Nat.succ_ne_zero (j + 1), ite_false] at h
    linear_combination h

#print axioms quadraticEuler_coefficients

end BSD
