module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.RingTheory.Norm.Defs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Constructing a halving certificate in a cubic algebra

The norm of `T + z` is represented by the characteristic polynomial of
multiplication by `-z`. Multiplying the two norm polynomials for `z` and
`-z` gives the certificate when `z² = x - α`.
-/

@[expose] public section

namespace BSD.TwoDescent

open Module Polynomial

variable {K : Type*} [CommRing K] [Algebra ℚ K]
variable (basis : Basis (Fin 3) ℚ K)

/-- The polynomial whose value at `t` is the norm of `t + z`. -/
noncomputable def normPolynomial (z : K) : ℚ[X] :=
  Matrix.charpoly (Algebra.leftMulMatrix basis (-z))

theorem eval_normPolynomial (z : K) (t : ℚ) :
    (normPolynomial basis z).eval t = Algebra.norm ℚ (algebraMap ℚ K t + z) := by
  have hs : Algebra.leftMulMatrix basis (algebraMap ℚ K t) = Matrix.scalar (Fin 3) t :=
    (Algebra.leftMulMatrix basis).commutes t
  rw [normPolynomial, Matrix.eval_charpoly, Algebra.norm_eq_matrix_det basis,
    map_neg, map_add, hs, sub_neg_eq_add]

include basis in
private theorem norm_neg_of_three (z : K) : Algebra.norm ℚ (-z) = -Algebra.norm ℚ z := by
  simp only [Algebra.norm_eq_matrix_det basis, map_neg, Matrix.det_neg, Fintype.card_fin]
  norm_num

private theorem normPolynomial_neg (z : K) :
    normPolynomial basis (-z) = -(normPolynomial basis z).comp (-X) := by
  apply Polynomial.funext
  intro t
  simp only [eval_normPolynomial, eval_neg, eval_comp, eval_X]
  rw [← norm_neg_of_three basis]
  congr 1
  rw [map_neg, neg_add, neg_neg]

private theorem normPolynomial_cubic (z : K) :
    normPolynomial basis z = X ^ 3 + C ((normPolynomial basis z).coeff 2) * X ^ 2 +
      C ((normPolynomial basis z).coeff 1) * X + C (Algebra.norm ℚ z) := by
  let p := normPolynomial basis z
  have hp : p.natDegree = 3 := by
    simp [p, normPolynomial, Matrix.charpoly_natDegree_eq_dim]
  have h₃ : p.coeff 3 = 1 := by
    rw [← hp]
    exact (Matrix.charpoly_monic (Algebra.leftMulMatrix basis (-z))).coeff_natDegree
  have h₀ : p.coeff 0 = Algebra.norm ℚ z := by
    change (normPolynomial basis z).coeff 0 = Algebra.norm ℚ z
    rw [coeff_zero_eq_eval_zero, eval_normPolynomial, map_zero, zero_add]
  calc
    p = ∑ i ∈ Finset.range 4, C (p.coeff i) * X ^ i :=
      p.as_sum_range_C_mul_X_pow' (by rw [hp]; decide)
    _ = _ := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
        pow_zero, pow_one, mul_one, h₀, h₃, C_1, one_mul]
      ring

/-- A square root of `x - α` produces both cubics for the halving certificate.
The hypothesis on the norm identifies the monic cubic of the model. -/
theorem exists_norm_halving_certificate (basis : Basis (Fin 3) ℚ K) (α : K) (a b c : ℚ)
    (hNorm : ∀ t : ℚ, Algebra.norm ℚ (algebraMap ℚ K t - α) = t ^ 3 + a * t ^ 2 + b * t + c)
    {x y : ℚ} (hP : y ^ 2 = x ^ 3 + a * x ^ 2 + b * x + c)
    (z : K) (hz : z ^ 2 = algebraMap ℚ K x - α) :
    ∃ s₁ s₂ : ℚ,
      (X ^ 3 + C s₁ * X ^ 2 + C s₂ * X - C y) *
          (X ^ 3 - C s₁ * X ^ 2 + C s₂ * X + C y) =
        -((C x - X ^ 2) ^ 3 + C a * (C x - X ^ 2) ^ 2 + C b * (C x - X ^ 2) + C c) := by
  have hsquare : (Algebra.norm ℚ z) ^ 2 = y ^ 2 := by
    rw [← map_pow, hz, hNorm, hP]
  have hsign : ∃ w : K, w ^ 2 = algebraMap ℚ K x - α ∧ Algebra.norm ℚ w = -y := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsquare with h | h
    · exact ⟨-z, by simpa only [neg_sq] using hz, by rw [norm_neg_of_three basis, h]⟩
    · exact ⟨z, hz, h⟩
  obtain ⟨w, hw, hn⟩ := hsign
  let s₁ := (normPolynomial basis w).coeff 2
  let s₂ := (normPolynomial basis w).coeff 1
  have hplus : normPolynomial basis w = X ^ 3 + C s₁ * X ^ 2 + C s₂ * X - C y := by
    rw [normPolynomial_cubic, hn, map_neg, sub_eq_add_neg]
  have hminus : normPolynomial basis (-w) = X ^ 3 - C s₁ * X ^ 2 + C s₂ * X + C y := by
    rw [normPolynomial_neg, hplus]
    simp only [sub_comp, add_comp, mul_comp, pow_comp, X_comp, C_comp]
    ring
  refine ⟨s₁, s₂, ?_⟩
  rw [← hplus, ← hminus]
  apply Polynomial.funext
  intro t
  simp only [eval_mul, eval_normPolynomial, eval_neg, eval_add, eval_pow, eval_sub, eval_C, eval_X]
  rw [← map_mul, ← hNorm (x - t ^ 2), ← norm_neg_of_three basis]
  congr 1
  rw [show (algebraMap ℚ K t + w) * (algebraMap ℚ K t + -w) =
    (algebraMap ℚ K t) ^ 2 - w ^ 2 by ring, hw, map_sub, map_pow]
  ring

#print axioms eval_normPolynomial
#print axioms exists_norm_halving_certificate

end BSD.TwoDescent
