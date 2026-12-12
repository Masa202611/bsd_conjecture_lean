module

public import ElevenA1Rank
public import ElevenA1CuspL
public import Mathlib.AlgebraicGeometry.EllipticCurve.LFunction
public import Mathlib.Analysis.Analytic.Order
import Mathlib.Tactic.NormNum

/-! Reduction of rank equality for the actual curve to the two modular comparisons. -/

@[expose] public section

namespace BSD.ElevenA1

open Complex UpperHalfPlane

/-- A level-eleven cusp form with the eta trace and the curve's Dirichlet
coefficients gives an entire continuation of the actual elliptic-curve series,
with analytic order equal to the algebraic rank. -/
theorem actual_rank_eq_of_eta_trace_and_coefficients
    (f : CuspForm (CongruenceSubgroup.Gamma0 11) 2)
    (hTrace : ∀ t : ℝ, 0 < t →
      f (ofComplex (I * (t : ℂ))) = ModularForm.eta (I * (t : ℂ)) ^ 2 *
        ModularForm.eta (11 * (I * (t : ℂ))) ^ 2)
    (hCoeff : ∀ n : ℕ, n ≠ 0 → (qExpansion 1 f).coeff n = ((model ℚ).LFunction n : ℂ)) :
    ∃ A : ℂ → ℂ, Differentiable ℂ A ∧
      (∀ s : ℂ, 2 < s.re → A s = (model ℚ).LSeries s) ∧
      analyticOrderAt A 1 = (Module.finrank ℤ RationalPoints : ℕ∞) := by
  have hk : (0 : ℤ) < 2 := by decide
  let A := ModularForm.L hk f
  have hA : Differentiable ℂ A := CuspForm.differentiable_L hk f
  have hValue : 0 < (A 1).re :=
    lt_of_lt_of_le (mul_pos (div_pos Real.pi_pos (by norm_num)) (Real.exp_pos _))
      (cuspL_one_re_ge_of_eta_trace hk f hTrace)
  have hNonzero : A 1 ≠ 0 := by
    intro hz
    rw [hz, zero_re] at hValue
    exact (lt_irrefl _ hValue).elim
  refine ⟨A, hA, ?_, ?_⟩
  · intro s hs
    have hs₀ : s ≠ 0 := by
      intro hz
      norm_num [hz] at hs
    have hSum := CuspForm.hasSum_L hk f (show (2 : ℝ) / 2 + 1 < s.re by norm_num; exact hs)
    rw [CongruenceSubgroup.strictWidthInfty_Gamma0 11] at hSum
    simp only [Complex.ofReal_one, Complex.one_cpow, one_mul] at hSum
    unfold WeierstrassCurve.LSeries LSeries
    refine (hSum.congr_fun ?_).tsum_eq.symm
    intro n
    rw [LSeries.term_of_ne_zero' hs₀]
    by_cases hn : n = 0
    · simp [hn, Complex.zero_cpow hs₀]
    · rw [hCoeff n hn]
      rfl
  · rw [rationalPoints_finrank_eq_zero, Nat.cast_zero]
    exact (hA.analyticAt 1).analyticOrderAt_eq_zero.mpr hNonzero

#print axioms actual_rank_eq_of_eta_trace_and_coefficients

end BSD.ElevenA1
