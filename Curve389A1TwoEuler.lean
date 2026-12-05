module

public import Mathlib.NumberTheory.ArithmeticFunction.Defs
public import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Data.Nat.PadicValNat
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-! The good-prime polynomial at 2 determines the full two-adic recurrence. -/

@[expose] public section

namespace BSD.Curve389A1

open PowerSeries

/-- The inverse formal series of the good-prime polynomial `1 + 2X + 2X²`. -/
noncomputable def twoEulerSeries : PowerSeries ℤ :=
  invOfUnit (1 + C 2 * X + C 2 * X ^ 2) 1

/-- Taking coefficient `j+1` in the polynomial times its inverse. -/
theorem twoEulerSeries_recurrence (j : ℕ) :
    coeff (j + 1) twoEulerSeries + (if j = 0 then 0 else 2 * coeff (j - 1) twoEulerSeries) =
      -2 * coeff j twoEulerSeries := by
  let Q : PowerSeries ℤ := 1 + C 2 * X + C 2 * X ^ 2
  have hInv : Q * twoEulerSeries = 1 := by
    unfold twoEulerSeries
    rw [mul_comm]
    apply invOfUnit_mul
    simp
  have h := congrArg (coeff (j + 1)) hInv
  change coeff (j + 1) ((1 + C 2 * X + C 2 * X ^ 2) * twoEulerSeries) = _ at h
  rw [add_mul, add_mul, one_mul, mul_assoc (C 2) X,
    mul_assoc (C 2) (X ^ 2), map_add, map_add, coeff_C_mul, coeff_C_mul,
    coeff_succ_X_mul, coeff_X_pow_mul', coeff_one] at h
  have hIndex : (if 2 ≤ j + 1 then coeff (j + 1 - 2) twoEulerSeries else 0) =
      if j = 0 then 0 else coeff (j - 1) twoEulerSeries := by
    by_cases hj : j = 0
    · simp [hj]
    · rw [ite_eq_right hj, ite_eq_left (by omega), show j + 1 - 2 = j - 1 by omega]
  rw [hIndex, ite_eq_right (Nat.succ_ne_zero j)] at h
  by_cases hj : j = 0 <;> simp [hj] at h ⊢ <;> linear_combination h

/-- If a multiplicative sequence has the coefficients of the prime-2 Euler
factor at powers of 2, the corresponding Hecke recurrence holds at every index. -/
theorem two_hecke_recurrence_of_multiplicative {a : ArithmeticFunction ℤ}
    (ha : a.IsMultiplicative) (hTwo : ∀ j : ℕ, a (2 ^ j) = coeff j twoEulerSeries) (n : ℕ) :
    a (2 * n) + (if n % 2 = 0 then 2 * a (n / 2) else 0) = -2 * a n := by
  by_cases hn : n = 0
  · simp [hn]
  let m := n.divMaxPow 2
  generalize hj : padicValNat 2 n = j
  have hm : ¬2 ∣ m := Nat.not_dvd_divMaxPow (by decide) hn
  have hCoprime : Nat.Coprime 2 m := (Nat.prime_two.coprime_iff_not_dvd).mpr hm
  have hDecomp : 2 ^ j * m = n := by
    rw [← hj, mul_comm]
    exact Nat.divMaxPow_mul_pow_padicValNat 2 n
  have hCoeff (k : ℕ) : a (2 ^ k * m) = coeff k twoEulerSeries * a m := by
    rw [ha.map_mul_of_coprime (hCoprime.pow_left k), hTwo]
  rw [← hDecomp, ← mul_assoc, ← pow_succ', hCoeff (j + 1), hCoeff j]
  have hLocal := twoEulerSeries_recurrence j
  cases j with
  | zero =>
      have hMod : m % 2 ≠ 0 := (Nat.dvd_iff_mod_eq_zero.not.mp hm)
      simp only [pow_zero, one_mul, ite_eq_right hMod, ite_true, add_zero] at hLocal ⊢
      linear_combination a m * hLocal
  | succ k =>
      have hEven : (2 ^ k.succ * m) % 2 = 0 := by
        rw [pow_succ', mul_assoc]
        omega
      have hDiv : (2 ^ k.succ * m) / 2 = 2 ^ k * m := by
        rw [pow_succ', mul_assoc]
        omega
      rw [ite_eq_left hEven, hDiv, hCoeff k]
      simp only [Nat.succ_ne_zero, ite_false, Nat.succ_sub_one] at hLocal
      linear_combination a m * hLocal

#print axioms twoEulerSeries_recurrence
#print axioms two_hecke_recurrence_of_multiplicative

end BSD.Curve389A1
