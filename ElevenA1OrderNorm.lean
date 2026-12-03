module

public import ElevenA1DescentField
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Coordinate arithmetic in the cubic descent field

Compute the entire multiplication matrix in the basis `1, θ, θ²`.
Its determinant gives the norm polynomial used for the integral-basis check.
-/

@[expose] public section

namespace BSD.ElevenA1

open Module

noncomputable def orderCoordinates (a b c : ℚ) : DescentField :=
  a • descentBasis 0 + b • descentBasis 1 + c • descentBasis 2

theorem orderCoordinates_eq (a b c : ℚ) :
    orderCoordinates a b c = algebraMap ℚ DescentField a +
      algebraMap ℚ DescentField b * descentTheta + algebraMap ℚ DescentField c * descentTheta ^ 2 := by
  simp [orderCoordinates, descentBasis_apply, Algebra.smul_def]

theorem exists_orderCoordinates (z : DescentField) : ∃ a b c : ℚ, orderCoordinates a b c = z := by
  refine ⟨descentBasis.repr z 0, descentBasis.repr z 1, descentBasis.repr z 2, ?_⟩
  simpa only [Fin.sum_univ_three, orderCoordinates] using descentBasis.sum_repr z

theorem orderCoordinates_add (a b c d e f : ℚ) :
    orderCoordinates (a + d) (b + e) (c + f) = orderCoordinates a b c + orderCoordinates d e f := by
  simp only [orderCoordinates_eq, map_add]
  ring

theorem orderCoordinates_scale (q a b c : ℚ) :
    orderCoordinates (q * a) (q * b) (q * c) = algebraMap ℚ DescentField q * orderCoordinates a b c := by
  simp only [orderCoordinates_eq, map_mul]
  ring

theorem orderCoordinates_mul_theta (a b c : ℚ) :
    orderCoordinates a b c * descentTheta = orderCoordinates (-2 * c) a (b + 2 * c) := by
  simp only [orderCoordinates_eq, map_neg, map_add, map_mul, map_ofNat]
  linear_combination algebraMap ℚ DescentField c * descentTheta_relation

theorem orderCoordinates_mul_theta_sq (a b c : ℚ) :
    orderCoordinates a b c * descentTheta ^ 2 =
      orderCoordinates (-2 * b - 4 * c) (-2 * c) (a + 2 * b + 4 * c) := by
  simp only [orderCoordinates_eq, map_neg, map_add, map_sub, map_mul, map_ofNat]
  linear_combination (algebraMap ℚ DescentField b +
    (descentTheta + 2) * algebraMap ℚ DescentField c) * descentTheta_relation

theorem leftMulMatrix_orderCoordinates (a b c : ℚ) :
    Algebra.leftMulMatrix descentBasis (orderCoordinates a b c) =
      !![a, -2 * c, -2 * b - 4 * c; b, a, -2 * c; c, b + 2 * c, a + 2 * b + 4 * c] := by
  apply Matrix.ext
  intro i j
  have casesFin : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2 := by decide
  rcases casesFin j with hj | hj | hj <;> subst j
  · rw [Algebra.leftMulMatrix_eq_repr_mul, show descentBasis 0 = 1 by simp [descentBasis_apply], mul_one]
    rcases casesFin i with hi | hi | hi <;> subst i <;> simp [orderCoordinates]
  · rw [Algebra.leftMulMatrix_eq_repr_mul, show descentBasis 1 = descentTheta by simp [descentBasis_apply],
      orderCoordinates_mul_theta]
    rcases casesFin i with hi | hi | hi <;> subst i <;> simp [orderCoordinates]
  · rw [Algebra.leftMulMatrix_eq_repr_mul,
      show descentBasis 2 = descentTheta ^ 2 by simp [descentBasis_apply], orderCoordinates_mul_theta_sq]
    rcases casesFin i with hi | hi | hi <;> subst i <;> simp [orderCoordinates]

theorem norm_orderCoordinates (a b c : ℚ) :
    Algebra.norm ℚ (orderCoordinates a b c) =
      a ^ 3 + 2 * a ^ 2 * b + 4 * a ^ 2 * c + 6 * a * b * c + 8 * a * c ^ 2 -
        2 * b ^ 3 - 4 * b ^ 2 * c + 4 * c ^ 3 := by
  rw [Algebra.norm_eq_matrix_det descentBasis, leftMulMatrix_orderCoordinates, Matrix.det_fin_three]
  norm_num
  ring

/-- The rational cubic form computing the norm in the power basis. -/
def orderNormForm (a b c : ℚ) : ℚ :=
  a ^ 3 + 2 * a ^ 2 * b + 4 * a ^ 2 * c + 6 * a * b * c + 8 * a * c ^ 2 -
    2 * b ^ 3 - 4 * b ^ 2 * c + 4 * c ^ 3

theorem norm_eq_orderNormForm (a b c : ℚ) :
    Algebra.norm ℚ (orderCoordinates a b c) = orderNormForm a b c :=
  norm_orderCoordinates a b c

/-- The potentially nonzero class at 11 has norm `2 * t³ / 11`. -/
theorem norm_orderCoordinates_eleven (t : ℚ) :
    Algebra.norm ℚ (orderCoordinates (4 * t / 11) (3 * t / 11) (t / 11)) = 2 * t ^ 3 / 11 := by
  rw [norm_orderCoordinates]
  ring

#print axioms exists_orderCoordinates
#print axioms leftMulMatrix_orderCoordinates
#print axioms norm_orderCoordinates
#print axioms norm_orderCoordinates_eleven

end BSD.ElevenA1
