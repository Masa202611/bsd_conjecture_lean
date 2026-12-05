module

public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.Ring

/-!
# Comparing analytic ranks, leading coefficients and root numbers

These local statements apply at every finite order of vanishing. A change of
normalization by a nonzero analytic factor preserves the order and rescales the
first Taylor coefficient. Reflection determines the parity of the order.
-/

@[expose] public section

namespace BSD

open Filter
open scoped Topology

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {f u : 𝕜 → 𝕜} {c : 𝕜} {r : ℕ}

/-- An analytic factor nonzero at the center preserves the order of vanishing. -/
theorem analyticOrderAt_mul_unit (hf : AnalyticAt 𝕜 f c) (hu : AnalyticAt 𝕜 u c)
    (hu₀ : u c ≠ 0) :
    analyticOrderAt (fun s => u s * f s) c = analyticOrderAt f c := by
  rw [analyticOrderAt_fun_mul hu hf, hu.analyticOrderAt_eq_zero.mpr hu₀, zero_add]

variable [CharZero 𝕜] [CompleteSpace 𝕜]

/-- At the first surviving Taylor index only the constant term of the
normalizing factor contributes. The statement also applies when `r = 0`. -/
theorem leadingTaylor_mul_eq (hf : AnalyticAt 𝕜 f c) (hu : AnalyticAt 𝕜 u c)
    (hr : (r : ℕ∞) ≤ analyticOrderAt f c) :
    iteratedDeriv r (fun s => u s * f s) c / (r.factorial : 𝕜) =
      u c * (iteratedDeriv r f c / (r.factorial : 𝕜)) := by
  have hzero := (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hf).mp hr
  have hDeriv : iteratedDeriv r (fun s => u s * f s) c = u c * iteratedDeriv r f c := by
    rw [iteratedDeriv_fun_mul hu.contDiffAt hf.contDiffAt, Finset.sum_eq_single 0]
    · simp
    · intro i hi hi₀
      have hri : r - i < r := by
        have hi' := Finset.mem_range.mp hi
        omega
      rw [hzero _ hri, mul_zero]
    · intro h
      exact (h (by simp)).elim
  rw [hDeriv, mul_div_assoc]

/-- A reflection functional equation identifies the root number with
`(-1)^r` at every finite order of vanishing `r`. -/
theorem rootNumber_eq_neg_one_pow_of_reflection (hf : AnalyticAt 𝕜 f c)
    (hr : analyticOrderAt f c = (r : ℕ∞)) {ε : 𝕜}
    (hReflection : (fun s => f (2 * c - s)) =ᶠ[𝓝 c] (fun s => ε * f s)) :
    ε = (-1 : 𝕜) ^ r := by
  have hne := ((analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero hf).mp hr).2
  have h := hReflection.iteratedDeriv_eq r
  rw [iteratedDeriv_comp_const_sub, iteratedDeriv_const_mul_field] at h
  simp only [smul_eq_mul, show 2 * c - c = c by ring] at h
  exact mul_right_cancel₀ hne h.symm

/-- Matching parity rules out the last possible gap in an interval of length one. -/
theorem analyticOrderAt_eq_of_reflection_and_bounds (hf : AnalyticAt 𝕜 f c)
    (hReflection : (fun s => f (2 * c - s)) =ᶠ[𝓝 c] (fun s => (-1 : 𝕜) ^ r * f s))
    (hLower : (r : ℕ∞) ≤ analyticOrderAt f c)
    (hUpper : analyticOrderAt f c ≤ ((r + 1 : ℕ) : ℕ∞)) :
    analyticOrderAt f c = (r : ℕ∞) := by
  let n := (analyticOrderAt f c).toNat
  have hn : (n : ℕ∞) = analyticOrderAt f c :=
    ENat.natCast_toNat (ne_top_of_le_ne_top (ENat.natCast_ne_top _) hUpper)
  have hlo : r ≤ n := by exact_mod_cast hLower.trans_eq hn.symm
  have hhi : n ≤ r + 1 := by exact_mod_cast hn.le.trans hUpper
  have hCases : n = r ∨ n = r + 1 := by omega
  rcases hCases with h | h
  · simpa only [h] using hn.symm
  · have hSign := rootNumber_eq_neg_one_pow_of_reflection hf hn.symm hReflection
    rw [h, pow_succ] at hSign
    have hpow : (-1 : 𝕜) ^ r ≠ 0 := pow_ne_zero _ (by simp)
    have hOne : (1 : 𝕜) = -1 :=
      mul_left_cancel₀ hpow (by simpa only [mul_one] using hSign)
    have hTwo : (2 : 𝕜) = 0 := calc
      (2 : 𝕜) = (1 : 𝕜) + 1 := by ring
      _ = (-1 : 𝕜) + 1 := congrArg (fun x : 𝕜 => x + 1) hOne
      _ = 0 := neg_add_cancel (1 : 𝕜)
    exact (two_ne_zero hTwo).elim

#print axioms analyticOrderAt_mul_unit
#print axioms leadingTaylor_mul_eq
#print axioms rootNumber_eq_neg_one_pow_of_reflection
#print axioms analyticOrderAt_eq_of_reflection_and_bounds

end BSD
