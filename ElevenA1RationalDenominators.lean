module

public import ElevenA1DescentPolynomial
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Rat.Lemmas
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Denominators of rational points in the 11a1 model

The leading term of an integral monic expression prevents cancellation of
its denominator. The affine equation then forces the denominators of x and y
to be a square and a cube of a single positive integer.
-/

@[expose] public section

namespace BSD.ElevenA1

private theorem den_leading_plus_den_mul (q : ℚ) (e : ℕ) (m : ℤ) :
    ((((q.num ^ e + (q.den : ℤ) * m : ℤ) : ℚ) / (q.den : ℚ) ^ e)).den = q.den ^ e := by
  have hc : IsCoprime (q.num ^ e + (q.den : ℤ) * m) (q.den : ℤ) := by
    obtain ⟨a, b, hb⟩ := q.isCoprime_num_den.pow_left (m := e)
    exact ⟨a, b - a * m, by linear_combination hb⟩
  have hg := Int.isCoprime_iff_gcd_eq_one.1 (hc.pow_right (n := e))
  have hpos : (0 : ℤ) < (q.den : ℤ) ^ e := pow_pos (by exact_mod_cast q.pos) _
  exact_mod_cast (Rat.den_div_eq_of_coprime hpos hg)

theorem den_y_sq_add_y (y : ℚ) : (y ^ 2 + y).den = y.den ^ 2 := by
  have hy : y ^ 2 + y =
      ((y.num ^ 2 + (y.den : ℤ) * y.num : ℤ) : ℚ) / (y.den : ℚ) ^ 2 := by
    conv_lhs => rw [← y.num_div_den]
    push_cast
    have hd : (y.den : ℚ) ≠ 0 := Nat.cast_ne_zero.2 y.den_nz
    field_simp
  rw [hy, den_leading_plus_den_mul]

theorem den_11a1_cubic (x : ℚ) : (x ^ 3 - x ^ 2 - 10 * x - 20).den = x.den ^ 3 := by
  let m : ℤ := -x.num ^ 2 - 10 * (x.den : ℤ) * x.num - 20 * (x.den : ℤ) ^ 2
  have hx : x ^ 3 - x ^ 2 - 10 * x - 20 =
      ((x.num ^ 3 + (x.den : ℤ) * m : ℤ) : ℚ) / (x.den : ℚ) ^ 3 := by
    conv_lhs => rw [← x.num_div_den]
    dsimp only [m]
    push_cast
    have hd : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.2 x.den_nz
    field_simp
    ring
  rw [hx, den_leading_plus_den_mul]

/-- The denominator squares and cubes use the same parameter. -/
theorem exists_common_denominator {x y : ℚ}
    (h : y ^ 2 + y = x ^ 3 - x ^ 2 - 10 * x - 20) :
    ∃ d : ℕ, d ≠ 0 ∧ x.den = d ^ 2 ∧ y.den = d ^ 3 := by
  have hd := congrArg Rat.den h
  rw [den_y_sq_add_y, den_11a1_cubic] at hd
  obtain ⟨d, hx, hy⟩ := Nat.exists_eq_pow_of_exponent_coprime_of_pow_eq_pow
    (by decide : Nat.Coprime 3 2) hd.symm
  exact ⟨d, fun hzero => x.den_nz (by simp [hx, hzero]), hx, hy⟩

theorem rational_coordinates_of_affine {x y : ℚ}
    (h : y ^ 2 + y = x ^ 3 - x ^ 2 - 10 * x - 20) :
    ∃ d : ℕ, d ≠ 0 ∧ Nat.Coprime x.num.natAbs d ∧
      x = (x.num : ℚ) / (d : ℚ) ^ 2 ∧ y = (y.num : ℚ) / (d : ℚ) ^ 3 := by
  obtain ⟨d, hd, hx, hy⟩ := exists_common_denominator h
  refine ⟨d, hd, ?_, ?_, ?_⟩
  · apply x.reduced.of_dvd_right
    exact ⟨d, by rw [hx, pow_two]⟩
  · simpa only [hx, Nat.cast_pow] using x.num_div_den.symm
  · simpa only [hy, Nat.cast_pow] using y.num_div_den.symm

#print axioms den_y_sq_add_y
#print axioms den_11a1_cubic
#print axioms exists_common_denominator
#print axioms rational_coordinates_of_affine

end BSD.ElevenA1
