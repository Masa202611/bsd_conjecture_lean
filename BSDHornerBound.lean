module

public import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Ring

/-! Rational upper bounds for real polynomials and their derivatives.
Coefficients are stored in increasing order of degree. -/

@[expose] public section
namespace BSD.Horner

def value {R : Type*} [Ring R] (x : R) : List ℤ → R
  | [] => 0
  | a :: l => a + x * value x l

def weights (i : ℕ) : List ℤ → List ℤ
  | [] => []
  | a :: l => (i : ℤ) * a :: weights (i+1) l

def upper (b : ℚ) : List ℤ → ℚ
  | [] => 0
  | a :: l => a + b * max 0 (upper b l)

theorem value_cast (x : ℚ) (l : List ℤ) : value (x : ℝ) l = (value x l : ℚ) := by
  induction l with
  | nil => simp [value]
  | cons a l ih => simp [value, ih]

theorem value_le_upper {x : ℝ} {b : ℚ} (hx : 0 ≤ x) (hb : x ≤ b) (l : List ℤ) :
    value x l ≤ (upper b l : ℝ) := by
  induction l with
  | nil => simp [value, upper]
  | cons a l ih =>
    simp only [value, upper, Rat.cast_add, Rat.cast_mul, Rat.cast_intCast, Rat.cast_max,
      Rat.cast_zero]
    exact add_le_add_right (mul_le_mul_of_nonneg_left (ih.trans (le_max_right _ _)) hx
      |>.trans (mul_le_mul_of_nonneg_right hb (le_max_left _ _))) _

theorem weights_succ (x : ℝ) (i : ℕ) (l : List ℤ) :
    value x (weights (i+1) l) = value x l + value x (weights i l) := by
  induction l generalizing i with
  | nil => simp [weights, value]
  | cons a l ih =>
    simp only [weights, value, ih (i+1)]
    push_cast
    ring

theorem derivative (x : ℝ) (l : List ℤ) :
    HasDerivAt (fun y => value y l) (value x (weights 1 l.tail)) x := by
  induction l with
  | nil => simpa [value, weights] using hasDerivAt_const x (0 : ℝ)
  | cons a l ih =>
    have h : value x (weights 1 l) = value x l + x * value x (weights 1 l.tail) := by
      rw [weights_succ x 0]
      cases l <;> simp [weights, value]
    rw [List.tail_cons, h]
    simpa only [value, one_mul, id_eq] using!
      ((hasDerivAt_id' x).mul ih).const_add (a : ℝ)

#print axioms value_cast
#print axioms value_le_upper
#print axioms weights_succ
#print axioms derivative

end BSD.Horner
