module

public import Curve389A1AxisOrder
public import Curve389A1Polynomial
public import BSDTail64
import Mathlib.Tactic.Linarith

/-! Sufficient series identities and growth for the interval certificate. -/

@[expose] public section
namespace BSD.Curve389A1

open Set

theorem tail_term {x a : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 3/4) (j : ℕ)
    (ha : |a| ≤ ((j : ℝ)+65)^2) :
    |a * x^(64+j)| ≤ ((j : ℝ)+65)^3 * (3/4 : ℝ)^(63+j) ∧
    |((j : ℝ)+64) * a * x^(63+j)| ≤ ((j : ℝ)+65)^3 * (3/4 : ℝ)^(63+j) := by
  have h0 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
  have hs : (x : ℝ) ≤ j+65 := by linarith
  have hd : (j : ℝ)+64 ≤ j+65 := by linarith
  have hp := pow_le_pow_left₀ hx hx' (63+j)
  rw [show 64+j = 63+j+1 by omega, pow_succ', ← mul_assoc, abs_mul, abs_mul,
    abs_of_nonneg hx, abs_of_nonneg (pow_nonneg hx (63+j)), abs_mul, abs_mul,
    abs_of_nonneg (show (0 : ℝ) ≤ j+64 by positivity), abs_of_nonneg (pow_nonneg hx (63+j))]
  constructor
  · exact mul_le_mul ((mul_le_mul ha hs hx (by positivity)).trans_eq
      (pow_succ ((j : ℝ)+65) 2).symm) hp (by positivity) (by positivity)
  · exact mul_le_mul ((mul_le_mul hd ha (abs_nonneg _) (by positivity)).trans_eq
      (pow_succ' ((j : ℝ)+65) 2).symm) hp (by positivity) (by positivity)

/-- Index j starts at coefficient a_(65+j). All signs and derivative
inequalities are conclusions. The prefix and the two sum identities must
still be checked for the actual form. -/
structure SeriesInput (f : CuspForm level389Group 2) (Q : ℝ → ℝ) (a : ℕ → ℝ) : Prop where
  series : ∀ t ∈ Ici fixedHeight, axisValue f t =
    ((Real.exp (-(2 * Real.pi * t)) * Q (Real.exp (-(2 * Real.pi * t))) : ℝ) : ℂ)
  cont : ContinuousOn Q (Icc 0 (3 / 4))
  growth : ∀ j : ℕ, |a j| ≤ ((j : ℝ)+65)^2
  remainder : ∀ x ∈ Icc (0 : ℝ) (3/4),
    HasSum (fun j : ℕ => a j * x^(64+j)) (Q x - prefix64 x)
  slope : ∀ x ∈ Ioo (0 : ℝ) (3/4),
    HasSum (fun j : ℕ => ((j : ℝ)+64) * a j * x^(63+j)) (deriv Q x - deriv prefix64 x)

theorem axis_of_series {f : CuspForm level389Group 2} {Q : ℝ → ℝ} {a : ℕ → ℝ}
    (h : SeriesInput f Q a) : AxisCertificate f Q := by
  have hb (x : ℝ) (hx : x ∈ Icc (0 : ℝ) (3/4)) : |Q x - prefix64 x| ≤ 1/40 :=
    tail64_sum (h.remainder x hx) (fun j => (tail_term hx.1 hx.2 j (h.growth j)).1)
  refine ⟨h.series, h.cont, ?_, ?_, ?_⟩
  · intro x hx
    have ht := tail64_sum (h.slope x hx)
      (fun j => (tail_term hx.1.le hx.2.le j (h.growth j)).2)
    linarith [(abs_le.mp ht).2, prefix64_deriv hx.1.le hx.2.le]
  · have hz : prefix64 0 = 1 := by
      change ((1 : ℤ) : ℝ) + 0 * _ = 1
      simp
    linarith [(abs_le.mp (hb 0 (by norm_num))).1]
  · linarith [(abs_le.mp (hb (2/5) (by norm_num))).2, prefix64_test]

theorem series_reduction_of_exact_level (h : ExactLevelData (model ℤ)) :
    ∃ (f : CuspForm level389Group 2) (A : ℂ → ℂ), LinkedForm f ∧ CurveContinuation A ∧
      (0 < analyticOrderAt A 1 ∧ analyticOrderAt A 1 < ⊤) ∧
      ((∃ Q a, SeriesInput f Q a) → ∀ B, CurveContinuation B → analyticOrderAt B 1 = 2) := by
  obtain ⟨f, A, hf, ha, hp, ht⟩ := axis_reduction_of_exact_level h
  exact ⟨f, A, hf, ha, hp, fun ⟨Q, _, hq⟩ => ht ⟨Q, axis_of_series hq⟩⟩

#print axioms tail_term
#print axioms axis_of_series
#print axioms series_reduction_of_exact_level

end BSD.Curve389A1
