module

public import ElevenA1OrderResidues
public import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
public import Mathlib.RingTheory.Trace.Defs
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.RingTheory.Trace.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The ring of integers of the 11a1 descent field

Trace integrality bounds the coordinate denominators by 22. Norm integrality
rules out both prime factors, after reduction by integer coordinates.
-/

@[expose] public section

namespace BSD.ElevenA1

open Module

local instance : FiniteDimensional ℚ DescentField := Module.Finite.of_basis descentBasis

/-- An element has integer coordinates in the basis `(1, θ, θ²)`. -/
def HasIntegralCoordinates (z : DescentField) : Prop :=
  ∃ a b c : ℤ, orderCoordinates (a : ℚ) (b : ℚ) (c : ℚ) = z

private theorem coordinates_integral (a b c : ℤ) :
    IsIntegral ℤ (orderCoordinates (a : ℚ) (b : ℚ) (c : ℚ)) := by
  rw [orderCoordinates_eq]
  simp only [map_intCast]
  exact ((isIntegral_intCast a).add ((isIntegral_intCast b).mul descentTheta_integral)).add
    ((isIntegral_intCast c).mul (descentTheta_integral.pow 2))

private theorem rational_integer_of_integral {q : ℚ} (h : IsIntegral ℤ q) :
    ∃ n : ℤ, (n : ℚ) = q := by
  obtain ⟨n, hn⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral h
  exact ⟨n, by simpa only [algebraMap_int_eq, Int.coe_castRingHom] using hn⟩

private theorem integer_trace {z : DescentField} (hz : IsIntegral ℤ z) :
    ∃ n : ℤ, (n : ℚ) = Algebra.trace ℚ DescentField z :=
  rational_integer_of_integral (Algebra.isIntegral_trace (L := ℚ) hz)

private theorem integer_norm {z : DescentField} (hz : IsIntegral ℤ z) :
    ∃ n : ℤ, (n : ℚ) = Algebra.norm ℚ z :=
  rational_integer_of_integral (Algebra.isIntegral_norm ℚ hz)

theorem trace_orderCoordinates (a b c : ℚ) :
    Algebra.trace ℚ DescentField (orderCoordinates a b c) = 3 * a + 2 * b + 4 * c := by
  rw [Algebra.trace_eq_matrix_trace descentBasis, leftMulMatrix_orderCoordinates,
    Matrix.trace, Fin.sum_univ_three]
  norm_num
  ring

theorem coordinates_of_scaled_22 {z : DescentField} (hz : IsIntegral ℤ z) :
    HasIntegralCoordinates (algebraMap ℚ DescentField 22 * z) := by
  obtain ⟨a, b, c, rfl⟩ := exists_orderCoordinates z
  obtain ⟨u, hu⟩ := integer_trace hz
  obtain ⟨v, hv⟩ := integer_trace (hz.mul descentTheta_integral)
  obtain ⟨w, hw⟩ := integer_trace (hz.mul (descentTheta_integral.pow 2))
  rw [trace_orderCoordinates] at hu
  rw [orderCoordinates_mul_theta, trace_orderCoordinates] at hv
  rw [orderCoordinates_mul_theta_sq, trace_orderCoordinates] at hw
  refine ⟨2 * u - 4 * v + 6 * w, -4 * u + 8 * v - w, 6 * u - v - 4 * w, ?_⟩
  have ha : ((2 * u - 4 * v + 6 * w : ℤ) : ℚ) = 22 * a := by
    push_cast
    linear_combination 2 * hu - 4 * hv + 6 * hw
  have hb : ((-4 * u + 8 * v - w : ℤ) : ℚ) = 22 * b := by
    push_cast
    linear_combination -4 * hu + 8 * hv - hw
  have hc : ((6 * u - v - 4 * w : ℤ) : ℚ) = 22 * c := by
    push_cast
    linear_combination 6 * hu - hv - 4 * hw
  rw [ha, hb, hc, orderCoordinates_scale]

private theorem coordinates_from_scaled (d : ℚ) (hd : d ≠ 0) {z : DescentField}
    (h : HasIntegralCoordinates (algebraMap ℚ DescentField d * z)) :
    ∃ a b c : ℤ, orderCoordinates ((a : ℚ) / d) ((b : ℚ) / d) ((c : ℚ) / d) = z := by
  obtain ⟨a, b, c, he⟩ := h
  refine ⟨a, b, c, ?_⟩
  rw [div_eq_inv_mul, div_eq_inv_mul, div_eq_inv_mul, orderCoordinates_scale, he,
    ← mul_assoc, ← map_mul, inv_mul_cancel₀ hd, map_one, one_mul]

private theorem fraction_shift (d : ℚ) (hd : d ≠ 0) (a b c r s t : ℚ) :
    orderCoordinates ((d * a + r) / d) ((d * b + s) / d) ((d * c + t) / d) =
      orderCoordinates a b c + orderCoordinates (r / d) (s / d) (t / d) := by
  simp only [add_div, mul_div_cancel_left₀ _ hd, orderCoordinates_add]

private theorem integral_of_remainder {z : DescentField} {a b c : ℤ} {r : DescentField}
    (hz : IsIntegral ℤ z) (h : orderCoordinates (a : ℚ) (b : ℚ) (c : ℚ) + r = z) :
    IsIntegral ℤ r := by
  rw [← h] at hz
  simpa only [add_sub_cancel_left] using hz.sub (coordinates_integral a b c)

private theorem no_half_denominator {z : DescentField} (hz : IsIntegral ℤ z)
    (h : HasIntegralCoordinates (algebraMap ℚ DescentField 2 * z)) : HasIntegralCoordinates z := by
  obtain ⟨a, b, c, he⟩ := coordinates_from_scaled 2 (by norm_num) h
  obtain ⟨A, r, ha⟩ := parity_split a
  obtain ⟨B, s, hb⟩ := parity_split b
  obtain ⟨C, t, hc⟩ := parity_split c
  have ha' : (a : ℚ) = 2 * (A : ℚ) + (r.val : ℚ) := by exact_mod_cast ha
  have hb' : (b : ℚ) = 2 * (B : ℚ) + (s.val : ℚ) := by exact_mod_cast hb
  have hc' : (c : ℚ) = 2 * (C : ℚ) + (t.val : ℚ) := by exact_mod_cast hc
  rw [ha', hb', hc', fraction_shift 2 (by norm_num)] at he
  obtain ⟨n, hn⟩ := integer_norm (integral_of_remainder hz he)
  rw [norm_eq_orderNormForm] at hn
  have hd := congrArg Rat.den hn
  rw [Rat.den_intCast] at hd
  obtain ⟨rfl, rfl, rfl⟩ := half_norm_den_eq_one r s t hd.symm
  refine ⟨A, B, C, ?_⟩
  rw [← he]
  simp [orderCoordinates]

private theorem no_eleven_denominator {z : DescentField} (hz : IsIntegral ℤ z)
    (h : HasIntegralCoordinates (algebraMap ℚ DescentField 11 * z)) : HasIntegralCoordinates z := by
  obtain ⟨a, b, c, he⟩ := coordinates_from_scaled 11 (by norm_num) h
  obtain ⟨u, hu⟩ := integer_trace hz
  obtain ⟨w, hw⟩ := integer_trace (hz.mul (descentTheta_integral.pow 2))
  rw [← he, trace_orderCoordinates] at hu
  rw [← he, orderCoordinates_mul_theta_sq, trace_orderCoordinates] at hw
  have hu' : 3 * a + 2 * b + 4 * c = 11 * u := by
    have hq : 3 * (a : ℚ) + 2 * (b : ℚ) + 4 * (c : ℚ) = 11 * (u : ℚ) := by
      linear_combination -11 * hu
    exact_mod_cast hq
  have hw' : 4 * a + 2 * b = 11 * w := by
    have hq : 4 * (a : ℚ) + 2 * (b : ℚ) = 11 * (w : ℚ) := by
      linear_combination -11 * hw
    exact_mod_cast hq
  obtain ⟨A, B, ha, hb⟩ := trace_eleven_residue a b c u w hu' hw'
  have ha' : (a : ℚ) = 11 * (A : ℚ) + 4 * (c : ℚ) := by exact_mod_cast ha
  have hb' : (b : ℚ) = 11 * (B : ℚ) + 3 * (c : ℚ) := by exact_mod_cast hb
  have hs : orderCoordinates (A : ℚ) (B : ℚ) 0 +
      orderCoordinates (4 * (c : ℚ) / 11) (3 * (c : ℚ) / 11) ((c : ℚ) / 11) = z := by
    rw [← fraction_shift 11 (by norm_num), ← ha', ← hb', mul_zero, zero_add, he]
  have hsz : orderCoordinates (A : ℚ) (B : ℚ) ((0 : ℤ) : ℚ) +
      orderCoordinates (4 * (c : ℚ) / 11) (3 * (c : ℚ) / 11) ((c : ℚ) / 11) = z := by
    simpa only [Int.cast_zero] using hs
  obtain ⟨k, hk⟩ := integer_norm (integral_of_remainder hz hsz)
  rw [norm_orderCoordinates_eleven] at hk
  obtain ⟨D, hD⟩ := eleven_dvd_of_norm_int c k hk
  have hD' : (c : ℚ) / 11 = (D : ℚ) := by
    apply (div_eq_iff (by norm_num : (11 : ℚ) ≠ 0)).2
    have hd : (c : ℚ) = 11 * (D : ℚ) := by exact_mod_cast hD
    rw [hd, mul_comm]
  refine ⟨A + 4 * D, B + 3 * D, D, ?_⟩
  rw [mul_div_assoc, mul_div_assoc, hD'] at hs
  push_cast
  have hh := orderCoordinates_add (A : ℚ) (B : ℚ) 0 (4 * (D : ℚ)) (3 * (D : ℚ)) (D : ℚ)
  rw [zero_add] at hh
  exact hh.trans hs

/-- The basis `(1, θ, θ²)` is an integral basis of the cubic descent field. -/
theorem isIntegral_iff_hasIntegralCoordinates (z : DescentField) :
    IsIntegral ℤ z ↔ HasIntegralCoordinates z := by
  constructor
  · intro hz
    have h22 := coordinates_of_scaled_22 hz
    have h22' : HasIntegralCoordinates (algebraMap ℚ DescentField 2 *
        (algebraMap ℚ DescentField 11 * z)) := by
      rw [← mul_assoc, ← map_mul, show (2 : ℚ) * 11 = 22 by norm_num]
      exact h22
    have h11 : IsIntegral ℤ (algebraMap ℚ DescentField 11 * z) := by
      simpa only [map_ofNat, Nat.cast_ofNat] using (isIntegral_natCast 11).mul hz
    exact no_eleven_denominator hz (no_half_denominator h11 h22')
  · rintro ⟨a, b, c, rfl⟩
    exact coordinates_integral a b c

/-- The ring of integers is precisely the order generated by θ. -/
theorem integralClosure_eq_adjoin_descentTheta :
    integralClosure ℤ DescentField = Algebra.adjoin ℤ {descentTheta} := by
  ext z
  rw [mem_integralClosure_iff]
  constructor
  · intro hz
    obtain ⟨a, b, c, rfl⟩ := (isIntegral_iff_hasIntegralCoordinates z).1 hz
    have hθ : descentTheta ∈ Algebra.adjoin ℤ ({descentTheta} : Set DescentField) :=
      Algebra.subset_adjoin (Set.mem_singleton _)
    rw [orderCoordinates_eq]
    simp only [map_intCast]
    exact add_mem (add_mem (Subalgebra.intCast_mem _ _) (mul_mem (Subalgebra.intCast_mem _ _) hθ))
      (mul_mem (Subalgebra.intCast_mem _ _) (pow_mem hθ 2))
  · suffices Algebra.adjoin ℤ ({descentTheta} : Set DescentField) ≤ integralClosure ℤ DescentField from
      fun h => (mem_integralClosure_iff ℤ DescentField).1 (this h)
    exact Algebra.adjoin_le (Set.singleton_subset_iff.mpr
      ((mem_integralClosure_iff ℤ DescentField).2 descentTheta_integral))

#print axioms trace_orderCoordinates
#print axioms coordinates_of_scaled_22
#print axioms isIntegral_iff_hasIntegralCoordinates
#print axioms integralClosure_eq_adjoin_descentTheta

end BSD.ElevenA1
