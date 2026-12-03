module

public import Mathlib.Data.Nat.Factorization.Defs
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# Recovering a positive rational number from all its prime valuations

For the refined BSD leading coefficient formula, once the normalized
terms are positive rationals, equality of the p-parts for all primes
suffices for equality. These lemmas express that final arithmetic step
using Mathlib's padicValRat.
-/

@[expose] public section

namespace BSD

theorem rat_eq_one_of_all_prime_valuations_zero {r : ℚ} (hr : 0 < r)
    (h : ∀ p : ℕ, p.Prime → padicValRat p r = 0) : r = 1 := by
  have hnum_pos : 0 < r.num := Rat.num_pos.mpr hr
  have hnum_ne : r.num.natAbs ≠ 0 :=
    fun hzero => hnum_pos.ne' (Int.natAbs_eq_zero.mp hzero)
  have hnd : r.num.natAbs = r.den := by
    apply Nat.eq_of_factorization_eq hnum_ne r.den_nz
    intro p
    by_cases hp : p.Prime
    · simpa only [padicValRat, padicValInt, Nat.multiplicity_eq_factorization hp,
        sub_eq_zero, Int.ofNat_inj] using h p hp
    · rw [Nat.factorization_eq_zero_of_not_prime _ hp, Nat.factorization_eq_zero_of_not_prime _ hp]
  have hnum : (r.den : ℤ) = r.num := by
    rw [← hnd]
    exact Int.natAbs_of_nonneg hnum_pos.le
  calc
    r = (r.num : ℚ) / (r.den : ℚ) := (Rat.num_div_den r).symm
    _ = (r.den : ℚ) / (r.den : ℚ) := by rw [← hnum, Int.cast_natCast]
    _ = 1 := div_self (Nat.cast_ne_zero.mpr r.den_nz)

theorem rat_eq_of_all_prime_valuations_eq {x y : ℚ} (hx : 0 < x) (hy : 0 < y)
    (h : ∀ p : ℕ, p.Prime → padicValRat p x = padicValRat p y) : x = y := by
  have hratio : x / y = 1 := by
    apply rat_eq_one_of_all_prime_valuations_zero (div_pos hx hy)
    intro p hp
    let : Fact p.Prime := ⟨hp⟩
    rw [padicValRat.div hx.ne' hy.ne', h p hp, sub_self]
  exact (div_eq_one_iff_eq hy.ne').mp hratio

#print axioms rat_eq_one_of_all_prime_valuations_zero
#print axioms rat_eq_of_all_prime_valuations_eq

end BSD
