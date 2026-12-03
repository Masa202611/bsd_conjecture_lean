module

public import ElevenA1Descent
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Data.Nat.Prime.Int
import Mathlib.RingTheory.Polynomial.Eisenstein.Criterion
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# Irreducibility input for the 2-descent on 11a1

Eisenstein's criterion applies over ℤ. The reduced numerator and denominator
of any rational root would both be even, so there are no rational roots.
-/

@[expose] public section

namespace BSD.ElevenA1

open Polynomial

theorem descentCubic_monic (R : Type*) [CommRing R] [Nontrivial R] :
    (descentCubic R).toPoly.Monic :=
  (descentCubic R).monic_of_a_eq_one rfl

theorem descentCubic_natDegree (R : Type*) [CommRing R] [Nontrivial R] :
    (descentCubic R).toPoly.natDegree = 3 :=
  (descentCubic R).natDegree_of_a_ne_zero (by simp [descentCubic])

theorem descentCubic_int_irreducible : Irreducible (descentCubic ℤ).toPoly := by
  have hm := descentCubic_monic ℤ
  have hdeg : (descentCubic ℤ).toPoly.degree = 3 := by
    rw [degree_eq_natDegree hm.ne_zero, descentCubic_natDegree]
    rfl
  have hprimeTwo : Prime (2 : ℤ) := Int.prime_two
  refine Polynomial.irreducible_of_eisenstein_criterion
    ((Ideal.span_singleton_prime hprimeTwo.ne_zero).2 hprimeTwo) ?_ ?_ ?_ ?_ hm.isPrimitive
  · rw [hm.leadingCoeff, Ideal.mem_span_singleton]
    decide
  · intro n hn
    rw [hdeg] at hn
    have hn' : n < 3 := by exact_mod_cast hn
    have hcases : n = 0 ∨ n = 1 ∨ n = 2 := by omega
    rcases hcases with rfl | rfl | rfl
    all_goals
      rw [Ideal.mem_span_singleton]
      norm_num [descentCubic, Cubic.toPoly, coeff_add, coeff_C_mul, coeff_X_pow]
  · rw [hdeg]
    norm_num
  · rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    norm_num [descentCubic, Cubic.toPoly, coeff_add, coeff_C_mul, coeff_X_pow]

/-- The characteristic-zero cubic used in the descent. -/
noncomputable def descentFieldPolynomial : ℚ[X] :=
  (descentCubic ℚ).toPoly

theorem descentFieldPolynomial_noRoot (r : ℚ) :
    ¬ IsRoot descentFieldPolynomial r := by
  intro hr
  change (descentCubic ℚ).toPoly.eval r = 0 at hr
  rw [eval_descentCubic, ← Rat.num_div_den r] at hr
  have hden : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_nz
  have hQ : (r.num : ℚ) ^ 3 - 2 * (r.num : ℚ) ^ 2 * (r.den : ℚ) +
      2 * (r.den : ℚ) ^ 3 = 0 := by
    calc
      _ = (r.den : ℚ) ^ 3 *
          (((r.num : ℚ) / (r.den : ℚ)) ^ 3 -
            2 * ((r.num : ℚ) / (r.den : ℚ)) ^ 2 + 2) := by
        field_simp
      _ = 0 := by rw [hr, mul_zero]
  have hZ : r.num ^ 3 - 2 * r.num ^ 2 * (r.den : ℤ) + 2 * (r.den : ℤ) ^ 3 = 0 := by
    exact_mod_cast hQ
  have hprimeTwo : Prime (2 : ℤ) := Int.prime_two
  have hnum_pow : (2 : ℤ) ∣ r.num ^ 3 :=
    ⟨r.num ^ 2 * (r.den : ℤ) - (r.den : ℤ) ^ 3, by linear_combination hZ⟩
  obtain ⟨k, hk⟩ := hprimeTwo.dvd_of_dvd_pow hnum_pow
  have hden_pow : (2 : ℤ) ∣ (r.den : ℤ) ^ 3 := by
    refine ⟨2 * k ^ 2 * ((r.den : ℤ) - k), ?_⟩
    apply mul_left_cancel₀ (a := (2 : ℤ)) (by norm_num)
    rw [hk] at hZ
    linear_combination hZ
  have hnum_nat : 2 ∣ r.num.natAbs := ⟨k.natAbs, by simp [hk, Int.natAbs_mul]⟩
  have hden_nat : 2 ∣ r.den := by
    exact_mod_cast hprimeTwo.dvd_of_dvd_pow hden_pow
  have hbad := Nat.dvd_gcd hnum_nat hden_nat
  have hreduced : Nat.gcd r.num.natAbs r.den = 1 := r.reduced
  rw [hreduced] at hbad
  exact (by decide : ¬ (2 : ℕ) ∣ 1) hbad

theorem descentFieldPolynomial_irreducible : Irreducible descentFieldPolynomial := by
  refine irreducible_of_degree_le_three_of_not_isRoot ?_ descentFieldPolynomial_noRoot
  norm_num [descentFieldPolynomial, descentCubic_natDegree, Finset.mem_Icc]

/-- The 2-torsion polynomial of the original model has no rational root. -/
theorem descentTwoTorsionPolynomial_noRoot (x : ℚ) :
    ¬ IsRoot (model ℚ).twoTorsionPolynomial.toPoly x := by
  intro hx
  let t := (descentCubicRootEquiv ℚ).symm ⟨x, hx⟩
  exact descentFieldPolynomial_noRoot t.val t.property

/-- Completing the square at an affine rational point gives a nonzero square. -/
theorem affine_descentSquare_ne_zero {x y : ℚ}
    (h : y ^ 2 + y = x ^ 3 - x ^ 2 - 10 * x - 20) :
    (y + 1 / 2) ^ 2 ≠ 0 := by
  intro hy
  apply descentTwoTorsionPolynomial_noRoot x
  change (model ℚ).twoTorsionPolynomial.toPoly.eval x = 0
  rw [eval_model_twoTorsion]
  linear_combination -4 * h + 4 * hy

/-- Distinct roots of the small cubic at 11 give distinct original x-coordinates. -/
theorem descentCubic_modEleven_data :
    (∀ t : ZMod 11, (descentCubic (ZMod 11)).toPoly.eval t = 0 ↔ t = 3 ∨ t = 5) ∧
      ((2 : ZMod 11) * 9 = 7) ∧
      (2 * (3 : ZMod 11) ^ 2 - 9 * 3 = 2) ∧
      (2 * (5 : ZMod 11) ^ 2 - 9 * 5 = 5) := by
  refine ⟨?_, by decide, by decide, by decide⟩
  intro t
  rw [eval_descentCubic]
  exact (by decide : ∀ u : ZMod 11, u ^ 3 - 2 * u ^ 2 + 2 = 0 ↔ u = 3 ∨ u = 5) t

#print axioms descentCubic_int_irreducible
#print axioms descentFieldPolynomial_noRoot
#print axioms descentFieldPolynomial_irreducible
#print axioms descentTwoTorsionPolynomial_noRoot
#print axioms affine_descentSquare_ne_zero
#print axioms descentCubic_modEleven_data

end BSD.ElevenA1
