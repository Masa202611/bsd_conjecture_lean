module

public import ElevenA1MellinBound
public import Mathlib.Analysis.MellinTransform
public import Mathlib.NumberTheory.ModularForms.DedekindEta
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The actual Dedekind eta product and its Mellin integral at one

The exponential definition used for the real inequalities agrees with Mathlib's
Dedekind eta function. At one, the complex Mellin transform is the real integral
viewed in the complex numbers.
-/

@[expose] public section

namespace BSD.ElevenA1

open MeasureTheory Set

theorem etaEulerProduct_eq_eta (z : ℂ) :
    etaEulerProduct (2 * Real.pi) z = ModularForm.eta z := by
  simp [etaEulerProduct, etaQ, ModularForm.eta, ModularForm.eta_q, Function.Periodic.qParam]

theorem levelElevenEtaEulerProduct_eq_eta (z : ℂ) :
    levelElevenEtaEulerProduct (2 * Real.pi) z = ModularForm.eta z ^ 2 * ModularForm.eta (11 * z) ^ 2 := by
  simp only [levelElevenEtaEulerProduct, etaEulerProduct_eq_eta]

theorem etaEulerProduct_hasMellin_one {b : ℝ} (hb : 0 < b) :
    HasMellin (fun t : ℝ => levelElevenEtaEulerProduct b (Complex.I * (t : ℂ))) 1
      ((∫ t in Ioi 0, etaEulerRealIntegrand b t : ℝ) : ℂ) := by
  have hi := etaEulerRealIntegrand_integrableOn hb
  have heq : EqOn
      (fun t : ℝ => (t : ℂ) ^ ((1 : ℂ) - 1) • levelElevenEtaEulerProduct b (Complex.I * (t : ℂ)))
      (fun t => Complex.ofRealCLM (etaEulerRealIntegrand b t)) (Ioi 0) := by
    intro t ht
    simp only [sub_self, Complex.cpow_zero, one_smul, Complex.ofRealCLM_apply, etaEulerRealIntegrand]
    rw [levelElevenEtaEulerProduct_imaginary hb ht, Complex.ofReal_re]
  refine ⟨(integrableOn_congr_fun heq measurableSet_Ioi).mpr
    (Complex.ofRealCLM.integrable_comp hi), ?_⟩
  rw [mellin, setIntegral_congr_fun measurableSet_Ioi heq]
  exact Complex.ofRealCLM.integral_comp_comm hi

theorem levelElevenEta_hasMellin_one :
    HasMellin (fun t : ℝ => ModularForm.eta (Complex.I * (t : ℂ)) ^ 2 *
      ModularForm.eta (11 * (Complex.I * (t : ℂ))) ^ 2) 1
      ((∫ t in Ioi 0, etaEulerRealIntegrand (2 * Real.pi) t : ℝ) : ℂ) := by
  have hb : 0 < 2 * Real.pi := mul_pos (by norm_num) Real.pi_pos
  have h := etaEulerProduct_hasMellin_one hb
  have heq :
      (fun t : ℝ => levelElevenEtaEulerProduct (2 * Real.pi) (Complex.I * (t : ℂ))) =
        (fun t : ℝ => ModularForm.eta (Complex.I * (t : ℂ)) ^ 2 *
          ModularForm.eta (11 * (Complex.I * (t : ℂ))) ^ 2) := by
    funext t
    exact levelElevenEtaEulerProduct_eq_eta _
  rw [heq] at h
  exact h

theorem levelElevenEta_mellin_one_re_ge :
    Real.exp (-(4 * Real.pi)) / 16 ≤
      (mellin (fun t : ℝ => ModularForm.eta (Complex.I * (t : ℂ)) ^ 2 *
        ModularForm.eta (11 * (Complex.I * (t : ℂ))) ^ 2) 1).re := by
  rw [levelElevenEta_hasMellin_one.2, Complex.ofReal_re]
  have h := etaEulerRealIntegral_lowerBound_of_two_le (b := 2 * Real.pi) (by linarith [Real.two_le_pi])
  simpa only [show (2 * Real.pi) * 2 = 4 * Real.pi by ring] using h

#print axioms etaEulerProduct_eq_eta
#print axioms levelElevenEta_hasMellin_one
#print axioms levelElevenEta_mellin_one_re_ge

end BSD.ElevenA1
