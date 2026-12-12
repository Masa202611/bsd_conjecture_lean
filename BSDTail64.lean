module

public import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A single summable bound for a normalized q-series and its derivative. -/

@[expose] public section
namespace BSD

theorem tail64_majorant (j : ℕ) :
    ((j : ℝ) + 65)^3 * (3/4 : ℝ)^(63+j) ≤ (1/200) * (4/5)^j := by
  induction j with
  | zero => norm_num
  | succ j ih =>
    have hj : (0 : ℝ) ≤ j := by positivity
    have h : (j : ℝ) + 1 + 65 ≤ 66/65 * (j+65) := by linarith
    rw [Nat.cast_succ, ← Nat.add_assoc, pow_succ, pow_succ (4/5 : ℝ)]
    calc
      _ ≤ (66/65 * ((j : ℝ)+65))^3 * ((3/4 : ℝ)^(63+j) * (3/4)) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h 3) (by positivity)
      _ = (((j : ℝ)+65)^3 * (3/4 : ℝ)^(63+j)) * ((66/65)^3 * (3/4)) := by ring
      _ ≤ (1/200 * (4/5 : ℝ)^j) * (4/5) :=
        mul_le_mul ih (by norm_num) (by norm_num) (by positivity)
      _ = _ := by ring

theorem tail64_sum {u : ℕ → ℝ} {a : ℝ} (ha : HasSum u a)
    (hu : ∀ j, |u j| ≤ ((j : ℝ)+65)^3 * (3/4 : ℝ)^(63+j)) :
    |a| ≤ 1/40 := by
  have hg := hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 4/5) (by norm_num)
  have h := ha.norm_le_of_bounded (hg.mul_left (1/200 : ℝ)) (fun j => by
    rw [Real.norm_eq_abs]
    exact (hu j).trans (tail64_majorant j))
  rw [Real.norm_eq_abs] at h
  exact h.trans (by norm_num)

#print axioms tail64_majorant
#print axioms tail64_sum

end BSD
