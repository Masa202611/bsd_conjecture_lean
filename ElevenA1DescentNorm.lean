module

public import ElevenA1Descent
public import Mathlib.RingTheory.Norm.Defs
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Square norm in the 2-descent on 11a1

In any characteristic-zero field with the indicated rational basis,
the norm of x - α is the cubic from the completed-square equation.
-/

@[expose] public section

namespace BSD.ElevenA1

open Module

variable {K : Type*} [Field K] [CharZero K] [Algebra ℚ K]
variable (θ : K) (b : Basis (Fin 3) ℚ K)
variable (ht : θ ^ 3 - 2 * θ ^ 2 + 2 = 0) (hb : ∀ i : Fin 3, b i = θ ^ (i : ℕ))
include ht hb

omit ht in
private theorem leftMul_subAlpha_zero (x : ℚ) :
    (algebraMap ℚ K x - xOfDescentRoot θ) * b 0 =
      x • b 0 + (7 / 2 : ℚ) • b 1 - (2 : ℚ) • b 2 := by
  simp [hb, xOfDescentRoot, Algebra.smul_def, map_ofNat, map_div₀]
  ring

private theorem leftMul_subAlpha_one (x : ℚ) :
    (algebraMap ℚ K x - xOfDescentRoot θ) * b 1 =
      (4 : ℚ) • b 0 + x • b 1 - (1 / 2 : ℚ) • b 2 := by
  simp [hb, xOfDescentRoot, Algebra.smul_def, map_ofNat]
  linear_combination (-2) * ht

private theorem leftMul_subAlpha_two (x : ℚ) :
    (algebraMap ℚ K x - xOfDescentRoot θ) * b 2 =
      b 0 + (4 : ℚ) • b 1 + (x - 1) • b 2 := by
  simp [hb, xOfDescentRoot, Algebra.smul_def, map_ofNat]
  linear_combination (-2 * θ - 1 / 2) * ht

theorem descentLeftMulMatrix (x : ℚ) :
    Algebra.leftMulMatrix b (algebraMap ℚ K x - xOfDescentRoot θ) =
      !![x, 4, 1; 7 / 2, x, 4; -2, -(1 / 2), x - 1] := by
  apply Matrix.ext
  intro i j
  have casesFin : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2 := by decide
  rcases casesFin j with hj | hj | hj <;> subst j
  · rw [Algebra.leftMulMatrix_eq_repr_mul, leftMul_subAlpha_zero θ b hb]
    rcases casesFin i with hi | hi | hi <;> subst i <;> simp
  · rw [Algebra.leftMulMatrix_eq_repr_mul, leftMul_subAlpha_one θ b ht hb]
    rcases casesFin i with hi | hi | hi <;> subst i <;> simp
  · rw [Algebra.leftMulMatrix_eq_repr_mul, leftMul_subAlpha_two θ b ht hb]
    rcases casesFin i with hi | hi | hi <;> subst i <;> simp

theorem descentNorm (x : ℚ) :
    Algebra.norm ℚ (algebraMap ℚ K x - xOfDescentRoot θ) =
      x ^ 3 - x ^ 2 - 10 * x - 79 / 4 := by
  rw [Algebra.norm_eq_matrix_det b, descentLeftMulMatrix θ b ht hb, Matrix.det_fin_three]
  norm_num
  ring

/-- For rational coordinates on 11a1, the descent representative has square norm. -/
theorem descentNorm_eq_square {x y : ℚ}
    (h : y ^ 2 + y = x ^ 3 - x ^ 2 - 10 * x - 20) :
    Algebra.norm ℚ (algebraMap ℚ K x - xOfDescentRoot θ) = (y + 1 / 2) ^ 2 := by
  rw [descentNorm θ b ht hb]
  linear_combination -h
#print axioms descentLeftMulMatrix
#print axioms descentNorm_eq_square

end BSD.ElevenA1
