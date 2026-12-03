module

public import ElevenA1IntegerCoordinates
public import ElevenA1RationalDenominators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Clearing the denominator of the descent representative

If `x = A/d²` and `y = B/d³`, the integral element `2d²(x - α)` has
coordinates `(2A, 7d², -4d²)` and norm `2(2B + d³)²`.
-/

@[expose] public section

namespace BSD.ElevenA1

noncomputable def descentNumerator (A : ℤ) (d : ℕ) : DescentIntegers :=
  integerCoordinates (2 * A) (7 * (d : ℤ) ^ 2) (-4 * (d : ℤ) ^ 2)

theorem coe_descentNumerator {x : ℚ} {A : ℤ} {d : ℕ} (hd : d ≠ 0)
    (hx : x = (A : ℚ) / (d : ℚ) ^ 2) :
    (descentNumerator A d : DescentField) =
      algebraMap ℚ DescentField (2 * (d : ℚ) ^ 2) * (algebraMap ℚ DescentField x - descentAlpha) := by
  have hd' : (d : DescentField) ≠ 0 := Nat.cast_ne_zero.mpr hd
  rw [hx]
  simp only [descentNumerator, coe_integerCoordinates, orderCoordinates_eq, Int.cast_mul, Int.cast_pow,
    Int.cast_ofNat, Int.cast_neg, Int.cast_natCast, map_intCast, map_natCast, map_ofNat, map_mul,
    map_pow, map_neg, map_div₀, descentAlpha, xOfDescentRoot]
  field_simp
  ring

theorem norm_descentNumerator {x y : ℚ} {A B : ℤ} {d : ℕ} (hd : d ≠ 0)
    (hx : x = (A : ℚ) / (d : ℚ) ^ 2) (hy : y = (B : ℚ) / (d : ℚ) ^ 3)
    (h : y ^ 2 + y = x ^ 3 - x ^ 2 - 10 * x - 20) :
    Algebra.norm ℚ (descentNumerator A d : DescentField) = 2 * (2 * (B : ℚ) + (d : ℚ) ^ 3) ^ 2 := by
  rw [coe_descentNumerator hd hx, map_mul, Algebra.norm_algebraMap_of_basis descentBasis,
    Fintype.card_fin, norm_subAlpha_eq_square h, hy]
  have hd' : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd
  field_simp

theorem map_descentNumerator {R : Type*} [CommRing R] (f : DescentIntegers →+* R) (A : ℤ) (d : ℕ) :
    f (descentNumerator A d) =
      2 * (A : R) - (d : R) ^ 2 * (4 * f integerTheta ^ 2 - 7 * f integerTheta) := by
  rw [descentNumerator, map_integerCoordinates]
  push_cast
  ring_nf

#print axioms coe_descentNumerator
#print axioms norm_descentNumerator
#print axioms map_descentNumerator

end BSD.ElevenA1
