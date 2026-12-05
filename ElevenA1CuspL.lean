module

public import ElevenA1EtaMellin
public import Mathlib.NumberTheory.ModularForms.LFunction
public import Mathlib.NumberTheory.LSeries.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The central value of a cusp form with the level-11 eta trace

The positive-axis trace suffices for the central Mellin value. A separate
comparison uses exact coefficients in the half-plane of convergence and
analytic uniqueness to identify entire continuations.
-/

@[expose] public section

namespace BSD.ElevenA1

open Complex Filter MeasureTheory Set UpperHalfPlane
open scoped Topology

variable {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic]
  {k : ℤ} (hk : 0 < k) {F : Type*} [FunLike F ℍ ℂ] [CuspFormClass F Γ k] (f : F)

/-- Deligne's complex gamma factor gives the uncompleted normalization at one. -/
theorem cuspL_one_eq_completed :
    ModularForm.L hk f 1 = ModularForm.Λ hk f 1 * (2 * (Real.pi : ℂ)) := by
  rw [ModularForm.L_apply_of_ne_zero hk f one_ne_zero, Gammaℂ_one]
  have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  simp

/-- Only the positive imaginary axis enters the central value. -/
theorem cuspL_one_re_ge_of_eta_trace
    (hTrace : ∀ t : ℝ, 0 < t →
      f (ofComplex (I * (t : ℂ))) = ModularForm.eta (I * (t : ℂ)) ^ 2 *
        ModularForm.eta (11 * (I * (t : ℂ))) ^ 2) :
    (Real.pi / 8) * Real.exp (-(4 * Real.pi)) ≤ (ModularForm.L hk f 1).re := by
  let g : ℝ → ℂ := fun t => ModularForm.eta (I * (t : ℂ)) ^ 2 *
    ModularForm.eta (11 * (I * (t : ℂ))) ^ 2
  have hMellin : ModularForm.Λ hk f 1 = mellin g 1 := by
    rw [CuspForm.Λ_eq_mellin hk f, mellin, mellin]
    exact setIntegral_congr_fun measurableSet_Ioi (fun t ht => by rw [hTrace t ht])
  have hBound : Real.exp (-(4 * Real.pi)) / 16 ≤ (mellin g 1).re :=
    levelElevenEta_mellin_one_re_ge
  rw [cuspL_one_eq_completed hk f, hMellin]
  have hRe : (mellin g 1 * (2 * (Real.pi : ℂ))).re =
      (mellin g 1).re * (2 * Real.pi) := by
    rw [← ofReal_ofNat, ← ofReal_mul, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
  rw [hRe]
  calc
    _ = (Real.exp (-(4 * Real.pi)) / 16) * (2 * Real.pi) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hBound (mul_nonneg (by norm_num) Real.pi_pos.le)

/-- A width-one cusp form and any entire continuation of its exact coefficient
series give the same function. The coefficient at index zero is immaterial. -/
theorem cuspL_eq_of_dirichlet_coefficients {a : ℕ → ℂ} {A : ℂ → ℂ}
    (hWidth : Γ.strictWidthInfty = 1)
    (hCoeff : ∀ n : ℕ, n ≠ 0 → (qExpansion 1 f).coeff n = a n)
    (hA : Differentiable ℂ A)
    (hSeries : ∀ s : ℂ, (k : ℝ) / 2 + 1 < s.re → A s = LSeries a s) :
    A = ModularForm.L hk f := by
  have hRight : ∀ s : ℂ, (k : ℝ) / 2 + 1 < s.re → A s = ModularForm.L hk f s := by
    intro s hs
    have hs0 : s ≠ 0 := by
      intro h
      have hk' : (0 : ℝ) < k := by exact_mod_cast hk
      simp [h] at hs
      linarith
    have hSum := CuspForm.hasSum_L hk f hs
    rw [hWidth] at hSum
    simp only [ofReal_one, one_cpow, one_mul] at hSum
    rw [hSeries s hs]
    refine (hSum.congr_fun ?_).tsum_eq
    intro n
    rw [LSeries.term_of_ne_zero' hs0]
    by_cases hn : n = 0
    · simp [hn, zero_cpow hs0]
    · rw [hCoeff n hn]
  let z : ℂ := ((k : ℝ) / 2 + 2 : ℝ)
  have hz : (k : ℝ) / 2 + 1 < z.re := by simp [z]
  have hNear : A =ᶠ[𝓝 z] ModularForm.L hk f := by
    have hRe : Tendsto Complex.re (𝓝 z) (𝓝 z.re) := Complex.continuous_re.continuousAt
    filter_upwards [hRe.eventually (Ioi_mem_nhds hz)] with s hs
    exact hRight s hs
  exact AnalyticOnNhd.eq_of_eventuallyEq (𝕜 := ℂ)
    (fun x _ => hA.analyticAt x) (fun x _ => (CuspForm.differentiable_L hk f).analyticAt x) hNear

#print axioms cuspL_one_eq_completed
#print axioms cuspL_one_re_ge_of_eta_trace
#print axioms cuspL_eq_of_dirichlet_coefficients

end BSD.ElevenA1
