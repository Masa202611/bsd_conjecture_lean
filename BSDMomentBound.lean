module

public import BSDAnalyticNormalization
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Upper bounds on analytic order from polynomial moment tests

When central derivatives are moments of a real kernel, a polynomial whose
weighted integral is positive gives an upper bound on the analytic order.
The coordinate can be the logarithm of the original Mellin variable.
-/

@[expose] public section

namespace BSD

open MeasureTheory

/-- If the weighted polynomial is nonnegative and has nonzero mass,
at least one moment at or below its degree is nonzero. -/
theorem exists_nonzero_moment_of_polynomial_test {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {x w : X → ℝ} {m : ℕ} (a : ℕ → ℝ)
    (hInt : ∀ j ≤ m, Integrable (fun t => x t ^ j * w t) μ)
    (hNonneg : ∀ᵐ t ∂μ, 0 ≤ ∑ j ∈ Finset.range (m + 1), a j * (x t ^ j * w t))
    (hMass : 0 < μ (Function.support (fun t =>
      ∑ j ∈ Finset.range (m + 1), a j * (x t ^ j * w t)))) :
    ∃ j ≤ m, (∫ t, x t ^ j * w t ∂μ) ≠ 0 := by
  have hTerm : ∀ j ∈ Finset.range (m + 1), Integrable (fun t => a j * (x t ^ j * w t)) μ :=
    fun j hj => (hInt j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))).const_mul (a j)
  have hPositive := (integral_pos_iff_support_of_nonneg_ae hNonneg
    (integrable_finsetSum _ hTerm)).2 hMass
  rw [integral_finsetSum _ hTerm] at hPositive
  by_contra! hZero
  have hSum : ∑ j ∈ Finset.range (m + 1), (∫ t, a j * (x t ^ j * w t) ∂μ) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    rw [integral_const_mul, hZero j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)), mul_zero]
  exact hPositive.ne' hSum

/-- An exact identification of derivatives with moments turns the polynomial
test into an analytic-rank upper bound. -/
theorem analyticOrderAt_le_of_polynomial_moment_test {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {x w : X → ℝ} {f : ℂ → ℂ} {c : ℂ} {m : ℕ} (a : ℕ → ℝ)
    (hf : AnalyticAt ℂ f c)
    (hMoment : ∀ j ≤ m, iteratedDeriv j f c = ((∫ t, x t ^ j * w t ∂μ : ℝ) : ℂ))
    (hInt : ∀ j ≤ m, Integrable (fun t => x t ^ j * w t) μ)
    (hNonneg : ∀ᵐ t ∂μ, 0 ≤ ∑ j ∈ Finset.range (m + 1), a j * (x t ^ j * w t))
    (hMass : 0 < μ (Function.support (fun t =>
      ∑ j ∈ Finset.range (m + 1), a j * (x t ^ j * w t)))) :
    analyticOrderAt f c ≤ (m : ℕ∞) := by
  obtain ⟨j, hj, hNonzero⟩ := exists_nonzero_moment_of_polynomial_test a hInt hNonneg hMass
  by_contra! hm
  have hjOrder : (j : ℕ∞) < analyticOrderAt f c :=
    lt_of_le_of_lt (by exact_mod_cast hj) hm
  have hLe : ((j + 1 : ℕ) : ℕ∞) ≤ analyticOrderAt f c := by
    rw [Nat.cast_add_one, ENat.add_one_le_iff (ENat.natCast_ne_top _)]
    exact hjOrder
  have hZero := (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hf).1 hLe j (Nat.lt_succ_self j)
  exact hNonzero (Complex.ofReal_eq_zero.mp ((hMoment j hj).symm.trans hZero))

#print axioms exists_nonzero_moment_of_polynomial_test
#print axioms analyticOrderAt_le_of_polynomial_moment_test

end BSD
