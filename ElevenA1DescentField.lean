module

public import ElevenA1DescentPolynomial
public import ElevenA1DescentNorm
public import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# The cubic field and square norm in the 2-descent for 11a1

Adjoin a root of the Eisenstein cubic. The norm of x - α in the
power basis 1, θ, θ² is the monic cubic in the completed-square
Weierstrass equation for 11a1.
-/

@[expose] public section

namespace BSD.ElevenA1

open Polynomial Module

instance descentFieldPolynomial_irreducibleFact : Fact (Irreducible descentFieldPolynomial) :=
  ⟨descentFieldPolynomial_irreducible⟩

/-- Q(θ), where θ³ − 2θ² + 2 = 0. -/
abbrev DescentField := AdjoinRoot descentFieldPolynomial

instance descentField_charZero : CharZero DescentField where
  cast_injective := by
    intro m n h
    have hQ : (m : ℚ) = n := by
      apply (algebraMap ℚ DescentField).injective
      simpa only [map_natCast] using h
    exact_mod_cast hQ

noncomputable def descentTheta : DescentField :=
  AdjoinRoot.root descentFieldPolynomial

theorem descentTheta_relation : descentTheta ^ 3 - 2 * descentTheta ^ 2 + 2 = 0 := by
  have h := AdjoinRoot.eval₂_root descentFieldPolynomial
  change (descentCubic ℚ).toPoly.eval₂ (AdjoinRoot.of descentFieldPolynomial) descentTheta = 0 at h
  simp only [descentCubic, Cubic.toPoly, eval₂_add, eval₂_mul, eval₂_pow, eval₂_X,
    eval₂_neg, eval₂_ofNat, map_one, map_zero, map_neg, map_ofNat, one_mul, zero_mul, add_zero] at h
  simpa only [sub_eq_add_neg, neg_mul] using h

theorem descentTheta_integral : IsIntegral ℤ descentTheta := by
  refine ⟨(descentCubic ℤ).toPoly, descentCubic_monic ℤ, ?_⟩
  simpa [aeval_def, descentCubic, Cubic.toPoly, eval₂_add, eval₂_mul,
    eval₂_pow, eval₂_C, eval₂_X, map_ofNat, sub_eq_add_neg] using descentTheta_relation

/-- The candidate unit 1 - θ has a polynomial inverse with integer coefficients. -/
theorem descentUnit_inverse :
    (1 - descentTheta) * (descentTheta ^ 2 - descentTheta - 1) = 1 := by
  linear_combination -descentTheta_relation

noncomputable def descentAlpha : DescentField :=
  xOfDescentRoot descentTheta

theorem descentAlpha_twoTorsion_root :
    (model DescentField).twoTorsionPolynomial.toPoly.eval descentAlpha = 0 :=
  ((descentCubicRootEquiv DescentField)
    ⟨descentTheta, (eval_descentCubic descentTheta).trans descentTheta_relation⟩).property

private theorem descentTheta_not_rational (r : ℚ) :
    algebraMap ℚ DescentField r ≠ descentTheta := by
  intro hr
  have h : r ^ 3 - 2 * r ^ 2 + 2 = 0 := by
    apply (algebraMap ℚ DescentField).injective
    simpa only [map_add, map_sub, map_mul, map_pow, map_ofNat, hr, map_zero] using
      descentTheta_relation
  exact descentFieldPolynomial_noRoot r ((eval_descentCubic r).trans h)

theorem descentAlpha_not_rational (r : ℚ) :
    algebraMap ℚ DescentField r ≠ descentAlpha := by
  intro hr
  have hrecover : descentRootOfX descentAlpha = descentTheta := by
    exact congrArg Subtype.val ((descentCubicRootEquiv DescentField).left_inv
      ⟨descentTheta, (eval_descentCubic descentTheta).trans descentTheta_relation⟩)
  have hmap : descentRootOfX (algebraMap ℚ DescentField r) =
      algebraMap ℚ DescentField (descentRootOfX r) := by
    simp only [descentRootOfX, map_add, map_sub, map_mul, map_pow, map_ofNat, map_div₀]
  exact descentTheta_not_rational (descentRootOfX r) (by rw [← hmap, hr, hrecover])

/-- The element x - α before taking its class modulo squares. -/
noncomputable def descentRepresentative (x : ℚ) : DescentFieldˣ :=
  Units.mk0 (algebraMap ℚ DescentField x - descentAlpha)
    (sub_ne_zero.mpr (descentAlpha_not_rational x))

theorem descentFieldPolynomial_monic : descentFieldPolynomial.Monic :=
  descentCubic_monic ℚ

theorem descentPowerBasis_dim :
    (AdjoinRoot.powerBasis' descentFieldPolynomial_monic).dim = 3 :=
  descentCubic_natDegree ℚ

/-- The ordered basis (1, θ, θ²) for computing the norm. -/
noncomputable def descentBasis : Basis (Fin 3) ℚ DescentField :=
  (AdjoinRoot.powerBasis' descentFieldPolynomial_monic).basis.reindex
    (finCongr descentPowerBasis_dim)

theorem descentBasis_apply (i : Fin 3) :
    descentBasis i = descentTheta ^ (i : ℕ) := by
  unfold descentBasis
  rw [Basis.reindex_apply, PowerBasis.basis_eq_pow]
  change descentTheta ^ ((finCongr descentPowerBasis_dim).symm i).val = descentTheta ^ i.val
  exact congrArg (fun n : ℕ => descentTheta ^ n) (finCongr_symm_apply_coe descentPowerBasis_dim i)

theorem descentField_finrank : Module.finrank ℚ DescentField = 3 := by
  simpa using Module.finrank_eq_card_basis descentBasis

theorem leftMulMatrix_subAlpha (x : ℚ) :
    Algebra.leftMulMatrix descentBasis (algebraMap ℚ DescentField x - descentAlpha) =
      !![x, 4, 1; 7 / 2, x, 4; -2, -(1 / 2), x - 1] :=
  descentLeftMulMatrix descentTheta descentBasis descentTheta_relation descentBasis_apply x

theorem norm_subAlpha (x : ℚ) :
    Algebra.norm ℚ (algebraMap ℚ DescentField x - descentAlpha) =
      x ^ 3 - x ^ 2 - 10 * x - 79 / 4 :=
  descentNorm descentTheta descentBasis descentTheta_relation descentBasis_apply x

/-- For rational coordinates on 11a1, the descent representative has square norm. -/
theorem norm_subAlpha_eq_square {x y : ℚ}
    (h : y ^ 2 + y = x ^ 3 - x ^ 2 - 10 * x - 20) :
    Algebra.norm ℚ (algebraMap ℚ DescentField x - descentAlpha) = (y + 1 / 2) ^ 2 :=
  descentNorm_eq_square descentTheta descentBasis descentTheta_relation descentBasis_apply h

theorem norm_descentRepresentative_eq_square {x y : ℚ}
    (h : y ^ 2 + y = x ^ 3 - x ^ 2 - 10 * x - 20) :
    Algebra.norm ℚ (descentRepresentative x : DescentField) = (y + 1 / 2) ^ 2 :=
  norm_subAlpha_eq_square h

#print axioms descentTheta_integral
#print axioms descentField_finrank
#print axioms descentUnit_inverse
#print axioms descentAlpha_twoTorsion_root
#print axioms descentAlpha_not_rational
#print axioms leftMulMatrix_subAlpha
#print axioms norm_descentRepresentative_eq_square

end BSD.ElevenA1
