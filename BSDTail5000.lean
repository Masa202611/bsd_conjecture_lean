module

public import BSDTail64
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A uniform error budget for the value and slope at q up to 0.992. -/

@[expose] public section
namespace BSD

theorem tail5000_majorant (j : ℕ) :
    ((j : ℝ) + 5001)^3 * (992/1000 : ℝ)^(4999+j) ≤ (7/1000000) * (993/1000)^j := by
  induction j with
  | zero =>
    have h : (992/1000 : ℝ)^4999 ≤ (45/100)^49 := by
      calc
        _ ≤ (992/1000 : ℝ)^(100*49) := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by decide)
        _ = ((992/1000 : ℝ)^100)^49 := pow_mul _ _ _
        _ ≤ _ := pow_le_pow_left₀ (by positivity) (by norm_num) _
    rw [Nat.add_zero, Nat.cast_zero, zero_add, pow_zero, mul_one]
    exact (mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ 5001^3)).trans (by norm_num)
  | succ j ih =>
    have hj : (0 : ℝ) ≤ j := by positivity
    have h : (j : ℝ) + 1 + 5001 ≤ 5002/5001 * (j+5001) := by linarith
    rw [Nat.cast_succ, ← Nat.add_assoc, pow_succ, pow_succ (993/1000 : ℝ)]
    calc
      _ ≤ (5002/5001 * ((j : ℝ)+5001))^3 * ((992/1000 : ℝ)^(4999+j) * (992/1000)) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h 3) (by positivity)
      _ = (((j : ℝ)+5001)^3 * (992/1000 : ℝ)^(4999+j)) * ((5002/5001)^3 * (992/1000)) := by
        generalize (992/1000 : ℝ)^(4999+j) = z
        ring
      _ ≤ (7/1000000 * (993/1000 : ℝ)^j) * (993/1000) :=
        mul_le_mul ih (by norm_num) (by norm_num) (by positivity)
      _ = _ := by ring

theorem tail5000_sum {u : ℕ → ℝ} {a : ℝ} (ha : HasSum u a)
    (hu : ∀ j, |u j| ≤ ((j : ℝ)+5001)^3 * (992/1000 : ℝ)^(4999+j)) :
    |a| ≤ 1/1000 := by
  have hg := hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 993/1000) (by norm_num)
  have h := ha.norm_le_of_bounded (hg.mul_left (7/1000000 : ℝ)) (fun j => by
    rw [Real.norm_eq_abs]
    exact (hu j).trans (tail5000_majorant j))
  rw [Real.norm_eq_abs] at h
  exact h.trans (by norm_num)

theorem tail5000_term {x a : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 992/1000) (j : ℕ)
    (ha : |a| ≤ ((j : ℝ)+5001)^2) :
    |a * x^(5000+j)| ≤ ((j : ℝ)+5001)^3 * (992/1000 : ℝ)^(4999+j) ∧
    |((j : ℝ)+5000) * a * x^(4999+j)| ≤ ((j : ℝ)+5001)^3 * (992/1000 : ℝ)^(4999+j) := by
  have h0 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
  have hs : (x : ℝ) ≤ j+5001 := by linarith
  have hd : (j : ℝ)+5000 ≤ j+5001 := by linarith
  have hp := pow_le_pow_left₀ hx hx' (4999+j)
  rw [show 5000+j = 4999+j+1 by omega, pow_succ', ← mul_assoc, abs_mul, abs_mul,
    abs_of_nonneg hx, abs_of_nonneg (pow_nonneg hx (4999+j)), abs_mul, abs_mul,
    abs_of_nonneg (show (0 : ℝ) ≤ j+5000 by positivity), abs_of_nonneg (pow_nonneg hx (4999+j))]
  constructor
  · exact mul_le_mul ((mul_le_mul ha hs hx (by positivity)).trans_eq
      (pow_succ ((j : ℝ)+5001) 2).symm) hp (by positivity) (by positivity)
  · exact mul_le_mul ((mul_le_mul hd ha (abs_nonneg _) (by positivity)).trans_eq
      (pow_succ' ((j : ℝ)+5001) 2).symm) hp (by positivity) (by positivity)

#print axioms tail5000_majorant
#print axioms tail5000_sum
#print axioms tail5000_term

end BSD
