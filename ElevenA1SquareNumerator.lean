module

public import ElevenA1FactorParity
public import ElevenA1RamificationAtTwo
public import FactorParitySquare
import Mathlib.RingTheory.Norm.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# The descent numerator is a square up to the factor over 2 and a unit
-/

@[expose] public section

namespace BSD.ElevenA1

theorem principalAbsoluteNorm_integerTheta : principalAbsoluteNorm integerTheta = 2 := by
  have h := coe_norm_integerCoordinates integerTheta
  rw [coe_integerTheta, show descentTheta = orderCoordinates 0 1 0 by simp [orderCoordinates_eq],
    norm_orderCoordinates] at h
  norm_num at h
  have hZ : Algebra.norm ℤ integerTheta = -2 := by exact_mod_cast h
  rw [principalAbsoluteNorm_eq_natAbs_norm, hZ]
  rfl

theorem prime_integerTheta : Prime integerTheta := by
  apply Ideal.prime_of_irreducible_absNorm_span
  change Irreducible (principalAbsoluteNorm integerTheta)
  rw [principalAbsoluteNorm_integerTheta]
  exact Nat.prime_two

private theorem integerTheta_dvd_descentNumerator (A : ℤ) (d : ℕ) :
    integerTheta ∣ descentNumerator A d := by
  have htwo : integerTheta ∣ (2 : DescentIntegers) :=
    dvd_trans (dvd_pow_self _ (by decide : (3 : ℕ) ≠ 0)) associated_two_integerTheta_cube.dvd'
  have h := map_descentNumerator (RingHom.id DescentIntegers) A d
  simp only [RingHom.id_apply] at h
  rw [h, show (4 : DescentIntegers) * integerTheta ^ 2 - 7 * integerTheta =
    (4 * integerTheta - 7) * integerTheta by ring]
  exact dvd_sub (dvd_mul_of_dvd_left htwo _) (dvd_mul_of_dvd_right (dvd_mul_left _ _) _)

theorem associated_square_theta_mul_descentNumerator {x y : ℚ} {A B : ℤ} {d : ℕ}
    (hd : d ≠ 0) (hx : x = (A : ℚ) / (d : ℚ) ^ 2) (hy : y = (B : ℚ) / (d : ℚ) ^ 3)
    (h : y ^ 2 + y = x ^ 3 - x ^ 2 - 10 * x - 20) (hcop : Nat.Coprime A.natAbs d) :
    ∃ w : DescentIntegers, Associated (w ^ 2) (integerTheta * descentNumerator A d) := by
  have hγ := descentNumerator_ne_zero_of_coordinates hd hx
  have hN := principalAbsoluteNorm_descentNumerator hd hx hy h
  let m := (2 * B + (d : ℤ) ^ 3).natAbs
  have hm : m ≠ 0 := by
    intro hzero
    have he : principalAbsoluteNorm (descentNumerator A d) = 0 :=
      hN.trans (by change 2 * m ^ 2 = 0; rw [hzero]; simp)
    rw [principalAbsoluteNorm_eq_natAbs_norm, Int.natAbs_eq_zero] at he
    exact hγ (Algebra.norm_eq_zero_iff.mp he)
  have hthetaγ := integerTheta_dvd_descentNumerator A d
  have hθ := prime_integerTheta
  have hprod := mul_ne_zero hθ.ne_zero hγ
  apply BSD.exists_associated_square_of_even_multiplicities hprod
  intro p hp
  rw [multiplicity_mul hp (FiniteMultiplicity.of_prime_left hp hprod)]
  by_cases hassoc : Associated p integerTheta
  · rw [← multiplicity_eq_of_associated_left (c := integerTheta) hassoc,
      ← multiplicity_eq_of_associated_left (c := descentNumerator A d) hassoc,
      hθ.irreducible.multiplicity_self,
      multiplicity_eq_factorization_absoluteNorm hcop hγ hθ.irreducible hthetaγ,
      hN, principalAbsoluteNorm_integerTheta]
    change Even (1 + (2 * m ^ 2).factorization 2)
    rw [Nat.factorization_mul (by decide : (2 : ℕ) ≠ 0) (pow_ne_zero _ hm), Finsupp.add_apply,
      Nat.prime_two.factorization, Finsupp.single_eq_same,
      Nat.factorization_pow, Finsupp.smul_apply, nsmul_eq_mul]
    exact ⟨1 + m.factorization 2, by omega⟩
  · rw [multiplicity_eq_zero_of_not_dvd
      ((hp.irreducible.dvd_irreducible_iff_associated hθ.irreducible).not.mpr hassoc), zero_add]
    by_cases hdvd : p ∣ descentNumerator A d
    · apply even_multiplicity_of_odd_norm_factor hd hx hy h hcop hp.irreducible hdvd
      intro hp₂
      exact hassoc (associated_of_factors_eq_abs_norm hcop hp.irreducible hθ.irreducible
        hdvd hthetaγ (hp₂.trans principalAbsoluteNorm_integerTheta.symm))
    · rw [multiplicity_eq_zero_of_not_dvd hdvd]
      exact ⟨0, rfl⟩

/-- Every affine descent representative is a square in the descent field times an integral unit. -/
theorem sub_descentAlpha_eq_unit_mul_square {x y : ℚ}
    (h : y ^ 2 + y = x ^ 3 - x ^ 2 - 10 * x - 20) :
    ∃ (u : DescentIntegersˣ) (w : DescentField),
      algebraMap ℚ DescentField x - descentAlpha = (u.val : DescentField) * w ^ 2 := by
  obtain ⟨d, hd, hcop, hx, hy⟩ := rational_coordinates_of_affine h
  obtain ⟨v, hv⟩ := associated_two_integerTheta_cube
  obtain ⟨w, u, hu⟩ := associated_square_theta_mul_descentNumerator hd hx hy h hcop
  let ι := (integralClosure ℤ DescentField).val
  let t := ι integerTheta
  let δ := algebraMap ℚ DescentField x - descentAlpha
  have ht : t ≠ 0 := fun he => prime_integerTheta.ne_zero (Subtype.ext he)
  have hdK : (d : DescentField) ≠ 0 := Nat.cast_ne_zero.mpr hd
  have hvK : 2 * ι v.val = t ^ 3 := by
    simpa only [t, map_mul, map_ofNat, map_pow] using congrArg (fun z => ι z) hv
  have hnum : ι (descentNumerator x.num d) = (2 * (d : DescentField) ^ 2) * δ := by
    change (descentNumerator x.num d : DescentField) = (2 * (d : DescentField) ^ 2) * δ
    simpa only [δ, map_mul, map_ofNat, map_pow, map_natCast] using coe_descentNumerator hd hx
  have huK : (ι w) ^ 2 * ι u.val = t * ((2 * (d : DescentField) ^ 2) * δ) := by
    have he := congrArg (fun z => ι z) hu
    simpa only [t, map_mul, map_pow, hnum] using he
  refine ⟨v * u, ι w / (t ^ 2 * (d : DescentField)), ?_⟩
  change δ = ι (v.val * u.val) * (ι w / (t ^ 2 * (d : DescentField))) ^ 2
  rw [map_mul]
  field_simp [ht, hdK]
  linear_combination -t * (d : DescentField) ^ 2 * δ * hvK - ι v.val * huK

/-- An integral unit in an affine descent representative has norm one. -/
theorem norm_eq_one_of_descent_eq_unit_mul_square {x y : ℚ}
    (h : y ^ 2 + y = x ^ 3 - x ^ 2 - 10 * x - 20)
    {u : DescentIntegersˣ} {w : DescentField}
    (hw : algebraMap ℚ DescentField x - descentAlpha = (u.val : DescentField) * w ^ 2) :
    Algebra.norm ℤ u.val = 1 := by
  rcases Int.isUnit_iff.mp (u.isUnit.map (Algebra.norm ℤ)) with hone | hneg
  · exact hone
  have hn := norm_subAlpha_eq_square h
  rw [hw, map_mul, map_pow, ← coe_norm_integerCoordinates, hneg] at hn
  simp only [Int.cast_neg, Int.cast_one, neg_one_mul] at hn
  have hpos := lt_of_le_of_ne (sq_nonneg (y + 1 / 2)) (affine_descentSquare_ne_zero h).symm
  have hnonpos : (y + 1 / 2) ^ 2 ≤ 0 := hn ▸ neg_nonpos.mpr (sq_nonneg (Algebra.norm ℚ w))
  exact (not_le_of_gt hpos hnonpos).elim

#print axioms principalAbsoluteNorm_integerTheta
#print axioms prime_integerTheta
#print axioms associated_square_theta_mul_descentNumerator
#print axioms sub_descentAlpha_eq_unit_mul_square
#print axioms norm_eq_one_of_descent_eq_unit_mul_square

end BSD.ElevenA1
