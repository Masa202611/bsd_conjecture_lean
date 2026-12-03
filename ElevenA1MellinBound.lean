module

public import ElevenA1EtaEuler
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.NormNum

/-!
# A lower bound for the real Mellin integral at one

The imaginary-axis product is positive on the entire positive ray. On `[1,2]`
its uniform lower bound contributes the same amount to its real integral.
-/

@[expose] public section

namespace BSD.ElevenA1

open MeasureTheory Set

noncomputable def etaEulerRealIntegrand (b t : ℝ) : ℝ :=
  (levelElevenEtaEulerProduct b (Complex.I * (t : ℂ))).re

/-- Given integrability on the positive ray, a compact subinterval gives an explicit bound. -/
theorem etaEulerRealIntegral_lowerBound {b : ℝ} (hb : 2 ≤ b)
    (hg : IntegrableOn (etaEulerRealIntegrand b) (Ioi 0)) :
    Real.exp (-(b * 2)) / 16 ≤ ∫ t in Ioi 0, etaEulerRealIntegrand b t := by
  let c := Real.exp (-(b * 2)) / 16
  have hsub : Icc (1 : ℝ) 2 ⊆ Ioi 0 :=
    fun _ ht => lt_of_lt_of_le (by norm_num) ht.1
  have hb₀ : 0 < b := lt_of_lt_of_le (by norm_num) hb
  calc
    c = ∫ _ in Icc (1 : ℝ) 2, c := by
      rw [setIntegral_const, Real.volume_real_Icc_of_le (by norm_num : (1 : ℝ) ≤ 2)]
      norm_num
    _ ≤ ∫ t in Icc (1 : ℝ) 2, etaEulerRealIntegrand b t := by
      refine setIntegral_mono_on (integrableOn_const measure_Icc_lt_top.ne) (hg.mono_set hsub)
        measurableSet_Icc ?_
      intro t ht
      exact levelElevenEtaEulerProduct_re_ge_on_Icc hb ht.1 ht.2
    _ ≤ ∫ t in Ioi 0, etaEulerRealIntegrand b t := by
      refine setIntegral_mono_set hg ?_ (ae_of_all _ hsub)
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact (levelElevenEtaEulerProduct_re_pos hb₀ ht).le

#print axioms etaEulerRealIntegral_lowerBound

end BSD.ElevenA1
