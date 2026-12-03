module

public import ElevenA1SquareNumerator
public import ElevenA1DescentInjective
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# Detecting the unit square class modulo the square of the prime over 2

For either parity of the common denominator, multiplying the affine descent representative
by a suitable square gives an integral element with residue 1 modulo `θ²`.
-/

@[expose] public section

namespace BSD.ElevenA1

local notation "θ" => integerTheta

noncomputable def thetaSquareIdeal : Ideal DescentIntegers := Ideal.span ({θ ^ 2} : Set DescentIntegers)

abbrev ThetaSquareResidue := DescentIntegers ⧸ thetaSquareIdeal

noncomputable def thetaSquareReduction : DescentIntegers →+* ThetaSquareResidue :=
  Ideal.Quotient.mk thetaSquareIdeal

@[simp] theorem two_eq_zero_thetaSquareResidue : (2 : ThetaSquareResidue) = 0 := by
  rw [← map_ofNat thetaSquareReduction 2]
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  apply Ideal.mem_span_singleton.mpr
  exact dvd_trans ⟨θ, by ring⟩ associated_two_integerTheta_cube.dvd'

@[simp] theorem thetaSquareReduction_theta_sq : (thetaSquareReduction θ) ^ 2 = 0 := by
  rw [← map_pow]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)

theorem thetaSquareReduction_theta_ne_zero : thetaSquareReduction θ ≠ 0 := by
  intro h
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h :
    θ ∈ Ideal.span ({θ ^ 2} : Set DescentIntegers))
  have he : θ * 1 = θ * (θ * r) := by simpa only [pow_two, mul_assoc, mul_one] using hr
  exact prime_integerTheta.irreducible.not_isUnit
    (isUnit_iff_exists_inv.mpr ⟨r, (mul_left_cancel₀ prime_integerTheta.ne_zero he).symm⟩)

private theorem intCast_eq_zero_or_one (a : ℤ) :
    (a : ThetaSquareResidue) = 0 ∨ (a : ThetaSquareResidue) = 1 := by
  obtain ⟨k, hk⟩ | ⟨k, hk⟩ := Int.even_or_odd a
  · exact Or.inl (by rw [← two_mul] at hk; simp [hk])
  · exact Or.inr (by simp [hk])

theorem thetaSquareReduction_sq_eq_zero_or_one (a : DescentIntegers) :
    thetaSquareReduction a ^ 2 = 0 ∨ thetaSquareReduction a ^ 2 = 1 := by
  obtain ⟨b, c, d, rfl⟩ := exists_integerCoordinates a
  rw [map_integerCoordinates]
  simp only [thetaSquareReduction_theta_sq, mul_zero, add_zero, add_sq,
    two_eq_zero_thetaSquareResidue, zero_mul, mul_pow]
  rcases intCast_eq_zero_or_one b with h | h <;> simp [h]

theorem thetaSquareReduction_one_sub_theta_not_square :
    ¬ ∃ r : ThetaSquareResidue, r ^ 2 = thetaSquareReduction (1 - θ) := by
  rintro ⟨r, hr⟩
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective r
  change thetaSquareReduction a ^ 2 = _ at hr
  rcases thetaSquareReduction_sq_eq_zero_or_one a with ha | ha
  · have he : thetaSquareReduction θ = 1 := by
      rw [ha, map_sub, map_one] at hr
      exact (sub_eq_zero.mp hr.symm).symm
    have hzero := thetaSquareReduction_theta_sq
    rw [he, one_pow] at hzero
    exact thetaSquareReduction_theta_ne_zero (he.trans hzero)
  · rw [ha, map_sub, map_one] at hr
    exact thetaSquareReduction_theta_ne_zero (sub_eq_self.mp hr.symm)

/-- Clearing the rational denominator by a square gives an integral representative of residue 1. -/
theorem exists_integral_descent_of_residue_one {x y : ℚ}
    (h : y ^ 2 + y = x ^ 3 - x ^ 2 - 10 * x - 20) :
    ∃ (s : DescentField) (q : DescentIntegers),
      (q : DescentField) = s ^ 2 * (algebraMap ℚ DescentField x - descentAlpha) ∧
      thetaSquareReduction q = 1 := by
  obtain ⟨d, hd, hcop, hx, _⟩ := rational_coordinates_of_affine h
  let A := x.num
  have hdK : (d : DescentField) ≠ 0 := Nat.cast_ne_zero.mpr hd
  have hscaled : (d : DescentField) ^ 2 * algebraMap ℚ DescentField x = (A : DescentField) := by
    rw [hx, map_div₀, map_pow, map_intCast, map_natCast]
    exact mul_div_cancel₀ _ (pow_ne_zero _ hdK)
  have hθ : descentTheta ^ 3 = 2 * (descentTheta ^ 2 - 1) := by
    linear_combination descentTheta_relation
  rcases Nat.even_or_odd' d with ⟨k, hk | hk⟩
  · let q : DescentIntegers := (A : DescentIntegers) - 8 * (k : DescentIntegers) ^ 2 * θ ^ 2 +
      14 * (k : DescentIntegers) ^ 2 * θ
    refine ⟨(d : DescentField), q, ?_, ?_⟩
    · change (integralClosure ℤ DescentField).val q =
        (d : DescentField) ^ 2 * (algebraMap ℚ DescentField x - descentAlpha)
      simp only [q, map_add, map_sub, map_mul, map_pow, map_ofNat, map_natCast, map_intCast]
      change _ - 8 * (k : DescentField) ^ 2 * descentTheta ^ 2 +
        14 * (k : DescentField) ^ 2 * descentTheta = _
      rw [mul_sub, hscaled, hk, Nat.cast_mul, Nat.cast_ofNat, descentAlpha, xOfDescentRoot]
      ring
    · have hA : (A : ThetaSquareResidue) = 1 := by
        rcases Int.even_or_odd A with hA | ⟨j, hj⟩
        · have ha : 2 ∣ A.natAbs := Int.natCast_dvd_natCast.mp
            (Int.dvd_natAbs.mpr (even_iff_two_dvd.mp hA))
          have he := Nat.dvd_gcd ha (show 2 ∣ d from ⟨k, hk⟩)
          rw [show A.natAbs.gcd d = 1 from hcop] at he
          norm_num at he
        · simp [hj]
      have h14 : (14 : ThetaSquareResidue) = 0 := by
        rw [show (14 : ThetaSquareResidue) = 2 * 7 by norm_num, two_eq_zero_thetaSquareResidue, zero_mul]
      simp [q, map_ofNat, h14, hA]
  · let q : DescentIntegers := (A : DescentIntegers) * θ ^ 2 -
      2 * (d : DescentIntegers) ^ 2 * θ ^ 4 + 7 * (d : DescentIntegers) ^ 2 * (θ ^ 2 - 1)
    refine ⟨descentTheta * (d : DescentField), q, ?_, ?_⟩
    · change (integralClosure ℤ DescentField).val q =
        (descentTheta * (d : DescentField)) ^ 2 * (algebraMap ℚ DescentField x - descentAlpha)
      simp only [q, map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, map_natCast, map_intCast]
      change _ * descentTheta ^ 2 - 2 * (d : DescentField) ^ 2 * descentTheta ^ 4 +
        7 * (d : DescentField) ^ 2 * (descentTheta ^ 2 - 1) = _
      rw [mul_pow, mul_assoc (descentTheta ^ 2), mul_sub ((d : DescentField) ^ 2),
        hscaled, descentAlpha, xOfDescentRoot]
      linear_combination -(7 / 2 : DescentField) * (d : DescentField) ^ 2 * hθ
    · have hd' : (d : ThetaSquareResidue) = 1 := by simp [hk]
      have h7 : (7 : ThetaSquareResidue) = 1 := by
        rw [show (7 : ThetaSquareResidue) = 2 * 3 + 1 by norm_num, two_eq_zero_thetaSquareResidue,
          zero_mul, zero_add]
      have hneg : (-1 : ThetaSquareResidue) = 1 := by
        apply neg_eq_iff_add_eq_zero.mpr
        simpa only [one_add_one_eq_two] using two_eq_zero_thetaSquareResidue
      simp [q, map_ofNat, hd', h7, hneg]

/-- The unit in an affine descent representative reduces to 1 modulo `θ²`. -/
theorem thetaSquareReduction_eq_one_of_descent_eq_unit_mul_square {x y : ℚ}
    (h : y ^ 2 + y = x ^ 3 - x ^ 2 - 10 * x - 20)
    {u : DescentIntegersˣ} {w : DescentField}
    (hw : algebraMap ℚ DescentField x - descentAlpha = (u.val : DescentField) * w ^ 2) :
    thetaSquareReduction u.val = 1 := by
  obtain ⟨s, q, hq, hr⟩ := exists_integral_descent_of_residue_one h
  let z := s * w
  have hvalue : (q : DescentField) = (u.val : DescentField) * z ^ 2 := by
    rw [hq, hw]
    simp only [z, mul_pow]
    ring
  have hinv : ((u⁻¹).val : DescentField) * (u.val : DescentField) = 1 := by
    let f := (integralClosure ℤ DescentField).val
    change f (u⁻¹).val * f u.val = 1
    rw [← map_mul, u.inv_mul, map_one]
  have hz : IsIntegral ℤ z := by
    apply IsIntegral.of_pow (n := 2) (by decide)
    have he : (((u⁻¹).val * q : DescentIntegers) : DescentField) = z ^ 2 := by
      change ((u⁻¹).val : DescentField) * (q : DescentField) = z ^ 2
      rw [hvalue, ← mul_assoc, hinv, one_mul]
    rw [← he]
    exact (mem_integralClosure_iff ℤ DescentField).mp ((u⁻¹).val * q).property
  let a : DescentIntegers := ⟨z, (mem_integralClosure_iff ℤ DescentField).mpr hz⟩
  have he : q = u.val * a ^ 2 := Subtype.ext hvalue
  rw [he, map_mul, map_pow] at hr
  rcases thetaSquareReduction_sq_eq_zero_or_one a with ha | ha
  · rw [ha, mul_zero] at hr
    exact (thetaSquareReduction_theta_ne_zero (by
      rw [← mul_one (thetaSquareReduction θ), ← hr, mul_zero])).elim
  · rwa [ha, mul_one] at hr

theorem norm_one_sub_integerTheta : Algebra.norm ℤ (1 - θ) = 1 := by
  have he : ((1 - θ : DescentIntegers) : DescentField) = orderCoordinates 1 (-1) 0 := by
    change (integralClosure ℤ DescentField).val (1 - θ) = _
    rw [map_sub, map_one, orderCoordinates_eq]
    change (1 : DescentField) - descentTheta = _
    simp [sub_eq_add_neg]
  have h := coe_norm_integerCoordinates (1 - θ)
  rw [he, norm_orderCoordinates] at h
  norm_num at h
  exact_mod_cast h

/-- If the norm-one units are cyclic, residue 1 modulo `θ²` forces a unit square. -/
theorem exists_unit_square_of_norm_one_of_residue_one (e : DescentIntegersˣ)
    (hgen : ∀ u : DescentIntegersˣ, Algebra.norm ℤ u.val = 1 → ∃ n : ℤ, u = e ^ n)
    (u : DescentIntegersˣ) (hnorm : Algebra.norm ℤ u.val = 1)
    (hr : thetaSquareReduction u.val = 1) : ∃ w : DescentIntegersˣ, u = w ^ 2 := by
  let : Nontrivial ThetaSquareResidue :=
    nontrivial_of_ne _ _ thetaSquareReduction_theta_ne_zero
  let ρ : DescentIntegersˣ →* ThetaSquareResidueˣ := Units.map thetaSquareReduction.toMonoidHom
  have hs (v : DescentIntegersˣ) : ρ v ^ 2 = 1 := by
    apply Units.ext
    change thetaSquareReduction v.val ^ 2 = 1
    exact (thetaSquareReduction_sq_eq_zero_or_one v.val).resolve_left
      (((ρ v) ^ 2).isUnit.ne_zero)
  have hb : IsUnit (1 - θ) := by simpa only [neg_sub] using isUnit_integerTheta_sub_one.neg
  obtain ⟨β, hβ⟩ := hb
  have hβnorm : Algebra.norm ℤ β.val = 1 := by rw [hβ, norm_one_sub_integerTheta]
  obtain ⟨m, hm⟩ := hgen β hβnorm
  have he : ρ e ≠ 1 := by
    intro he
    have hbρ : ρ β = 1 := by simp [hm, he]
    have heval : thetaSquareReduction (1 - θ) = 1 := by
      rw [← hβ]
      exact congrArg Units.val hbρ
    exact thetaSquareReduction_one_sub_theta_not_square ⟨1, by rw [heval, one_pow]⟩
  obtain ⟨n, hn⟩ := hgen u hnorm
  have hrn : ρ e ^ n = 1 := by
    rw [← map_zpow, ← hn]
    exact Units.ext hr
  rcases Int.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
  · rw [← two_mul] at hk
    refine ⟨e ^ k, ?_⟩
    rw [hn, hk, zpow_mul']
    rfl
  · have h2 : ρ e ^ (2 : ℤ) = 1 := hs e
    rw [hk, zpow_add, zpow_mul, h2, one_zpow, one_mul, zpow_one] at hrn
    exact (he hrn).elim

/-- Under the cyclic description of the norm-one units, the affine descent class is trivial. -/
theorem sub_descentAlpha_isSquare_of_norm_one_units_cyclic (e : DescentIntegersˣ)
    (hgen : ∀ u : DescentIntegersˣ, Algebra.norm ℤ u.val = 1 → ∃ n : ℤ, u = e ^ n)
    {x y : ℚ} (h : y ^ 2 + y = x ^ 3 - x ^ 2 - 10 * x - 20) :
    ∃ w : DescentField, algebraMap ℚ DescentField x - descentAlpha = w ^ 2 := by
  obtain ⟨u, w, hw⟩ := sub_descentAlpha_eq_unit_mul_square h
  obtain ⟨v, hsq⟩ := exists_unit_square_of_norm_one_of_residue_one e hgen u
    (norm_eq_one_of_descent_eq_unit_mul_square h hw)
    (thetaSquareReduction_eq_one_of_descent_eq_unit_mul_square h hw)
  refine ⟨(v.val : DescentField) * w, ?_⟩
  rw [hw, hsq, mul_pow]
  rfl

/-- Connecting the norm-one unit calculation to the 2-descent kernel makes doubling surjective. -/
theorem exists_rational_double_of_norm_one_units_cyclic (e : DescentIntegersˣ)
    (hgen : ∀ u : DescentIntegersˣ, Algebra.norm ℤ u.val = 1 → ∃ n : ℤ, u = e ^ n)
    (P : RationalPoints) : ∃ Q : RationalPoints, Q + Q = P := by
  apply (descentMap_eq_one_iff_exists_double P).mp
  cases P with
  | zero => exact map_one descentMap
  | some x y hs =>
    have h : y ^ 2 + y = x ^ 3 - x ^ 2 - 10 * x - 20 := by
      have he := ((model ℚ).toAffine.equation_iff x y).mp hs.1
      simpa [model, sub_eq_add_neg] using he
    obtain ⟨w, hw⟩ := sub_descentAlpha_isSquare_of_norm_one_units_cyclic e hgen h
    rw [descentMap_affine]
    exact BSD.TwoDescent.squareClass_units_eq_one_of_coe_eq_sq (descentRepresentative x) hw

#print axioms thetaSquareReduction_theta_ne_zero
#print axioms thetaSquareReduction_sq_eq_zero_or_one
#print axioms thetaSquareReduction_one_sub_theta_not_square
#print axioms exists_integral_descent_of_residue_one
#print axioms thetaSquareReduction_eq_one_of_descent_eq_unit_mul_square
#print axioms norm_one_sub_integerTheta
#print axioms exists_unit_square_of_norm_one_of_residue_one
#print axioms sub_descentAlpha_isSquare_of_norm_one_units_cyclic
#print axioms exists_rational_double_of_norm_one_units_cyclic

end BSD.ElevenA1
