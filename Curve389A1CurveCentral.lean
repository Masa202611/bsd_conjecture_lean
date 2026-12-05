module

public import Curve389A1ActualEuler
public import Curve389A1EulerCentral
public import Mathlib.NumberTheory.LSeries.Basic
import Mathlib.Tactic.NormNum

/-! Central vanishing for continuations of the actual curve's Dirichlet series. -/

@[expose] public section

namespace BSD.Curve389A1

open UpperHalfPlane WeierstrassCurve

/-- An entire continuation of the formal Dirichlet series of `389a1` has
central value zero if a level-389 weight-two cusp form has the same positive
Fourier coefficients. The Euler factor and multiplicativity are theorems
about the actual Weierstrass model. -/
theorem actualLFunction_continuation_one_eq_zero
    (f : CuspForm level389Group 2)
    (hCoeff : ∀ n : ℕ, n ≠ 0 → (qExpansion 1 f).coeff n = ((model ℚ).LFunction n : ℂ))
    {A : ℂ → ℂ} (hA : Differentiable ℂ A)
    (hSeries : ∀ s : ℂ, 2 < s.re → A s = (model ℚ).LSeries s) : A 1 = 0 :=
  dirichletContinuation_one_eq_zero_of_twoEulerSeries f (model ℚ).LFunction_isMultiplicative
    actualLFunction_apply_two_pow hCoeff hA hSeries

/-- The modular form with matching coefficients supplies an entire
continuation of the curve's Dirichlet series and gives its central vanishing. -/
theorem actualLFunction_exists_entire_continuation_with_zero
    (f : CuspForm level389Group 2)
    (hCoeff : ∀ n : ℕ, n ≠ 0 → (qExpansion 1 f).coeff n = ((model ℚ).LFunction n : ℂ)) :
    ∃ A : ℂ → ℂ, Differentiable ℂ A ∧
      (∀ s : ℂ, 2 < s.re → A s = (model ℚ).LSeries s) ∧ A 1 = 0 := by
  have hk : (0 : ℤ) < 2 := by decide
  refine ⟨ModularForm.L hk f, CuspForm.differentiable_L hk f, ?_,
    cuspL_one_eq_zero_of_twoEulerSeries f (model ℚ).LFunction_isMultiplicative
      actualLFunction_apply_two_pow hCoeff⟩
  intro s hs
  have hs0 : s ≠ 0 := by
    intro he
    norm_num [he] at hs
  have hSum := CuspForm.hasSum_L hk f (show (2 : ℝ) / 2 + 1 < s.re by norm_num; exact hs)
  rw [CongruenceSubgroup.strictWidthInfty_Gamma0 389] at hSum
  simp only [Complex.ofReal_one, Complex.one_cpow, one_mul] at hSum
  unfold WeierstrassCurve.LSeries LSeries
  refine (hSum.congr_fun ?_).tsum_eq.symm
  intro n
  rw [LSeries.term_of_ne_zero' hs0]
  by_cases hn : n = 0
  · simp [hn, Complex.zero_cpow hs0]
  · rw [hCoeff n hn]
    rfl

#print axioms actualLFunction_continuation_one_eq_zero
#print axioms actualLFunction_exists_entire_continuation_with_zero

end BSD.Curve389A1
