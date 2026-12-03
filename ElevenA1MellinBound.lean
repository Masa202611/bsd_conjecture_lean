module

public import ElevenA1EtaEuler
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Tactic.NormNum

/-!
# A lower bound for the real Mellin integral at one

The imaginary-axis product is positive on the entire positive ray. On `[1,2]`
its uniform lower bound contributes the same amount to its real integral.
-/

@[expose] public section

namespace BSD.ElevenA1

open Filter MeasureTheory Set
open scoped BigOperators Topology

noncomputable def etaEulerRealIntegrand (b t : ℝ) : ℝ :=
  (levelElevenEtaEulerProduct b (Complex.I * (t : ℂ))).re

private theorem realQProduct_le_one {q : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q < 1) :
    realQProduct q ≤ 1 := by
  have h := (realQProduct_isGLB_prefixes hq₀ hq₁).1 (mem_range_self (f := partialQProduct q 0) 0)
  simpa [partialQProduct] using h

private theorem tendsto_partialQProduct {q : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q < 1) :
    Tendsto (partialQProduct q 0) atTop (𝓝 (realQProduct q)) :=
  tendsto_atTop_isGLB (partialQProduct_antitone hq₀ hq₁ 0)
    (realQProduct_isGLB_prefixes hq₀ hq₁)

private theorem measurable_partialQProduct (n : ℕ) :
    Measurable (fun q : ℝ => partialQProduct q 0 n) := by
  unfold partialQProduct
  exact Finset.measurable_fun_prod _ fun i _ =>
    measurable_const.sub (measurable_id.pow_const (0 + i + 1))

private theorem aemeasurable_etaEulerRealIntegrand {b : ℝ} (hb : 0 < b) :
    AEMeasurable (etaEulerRealIntegrand b) (volume.restrict (Ioi (0 : ℝ))) := by
  let q (t : ℝ) := Real.exp (-(b * t))
  have hq : Measurable q := Real.continuous_exp.measurable.comp
    ((measurable_const.mul measurable_id).neg)
  let f (n : ℕ) (t : ℝ) := q t * (partialQProduct (q t) 0 n) ^ 2 *
    (partialQProduct (q t ^ 11) 0 n) ^ 2
  apply aemeasurable_of_tendsto_metrizable_ae' (f := f)
  · intro n
    exact ((hq.mul (((measurable_partialQProduct n).comp hq).pow_const 2)).mul
      (((measurable_partialQProduct n).comp (hq.pow_const 11)).pow_const 2)).aemeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hq₀ : 0 ≤ q t := (Real.exp_pos _).le
    have hq₁ : q t < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos hb ht))
    rw [etaEulerRealIntegrand, levelElevenEtaEulerProduct_imaginary hb ht, Complex.ofReal_re]
    exact (tendsto_const_nhds.mul ((tendsto_partialQProduct hq₀ hq₁).pow 2)).mul
      ((tendsto_partialQProduct (pow_nonneg hq₀ 11) (pow_lt_one₀ hq₀ hq₁ (by decide))).pow 2)

/-- The eta product on the positive imaginary axis is bounded by its leading exponential. -/
theorem etaEulerRealIntegrand_le_exp {b t : ℝ} (hb : 0 < b) (ht : 0 < t) :
    etaEulerRealIntegrand b t ≤ Real.exp (-(b * t)) := by
  let q := Real.exp (-(b * t))
  have hq₀ : 0 ≤ q := (Real.exp_pos _).le
  have hq₁ : q < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos hb ht))
  have hq11₀ : 0 ≤ q ^ 11 := pow_nonneg hq₀ 11
  have hq11₁ : q ^ 11 < 1 := pow_lt_one₀ hq₀ hq₁ (by decide)
  have h1 := pow_le_one₀ (realQProduct_pos hq₀ hq₁).le (realQProduct_le_one hq₀ hq₁) (n := 2)
  have h11 := pow_le_one₀ (realQProduct_pos hq11₀ hq11₁).le (realQProduct_le_one hq11₀ hq11₁) (n := 2)
  rw [etaEulerRealIntegrand, levelElevenEtaEulerProduct_imaginary hb ht, Complex.ofReal_re]
  change q * realQProduct q ^ 2 * realQProduct (q ^ 11) ^ 2 ≤ q
  exact (mul_le_of_le_one_right (mul_nonneg hq₀ (sq_nonneg _)) h11).trans
    (mul_le_of_le_one_right hq₀ h1)

/-- The real integrand at one is integrable on the positive ray. -/
theorem etaEulerRealIntegrand_integrableOn {b : ℝ} (hb : 0 < b) :
    IntegrableOn (etaEulerRealIntegrand b) (Ioi 0) := by
  have hexp : IntegrableOn (fun t : ℝ => Real.exp (-(b * t))) (Ioi 0) := by
    simpa only [neg_mul] using integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hb) 0
  refine hexp.mono_nonneg (aemeasurable_etaEulerRealIntegrand hb).aestronglyMeasurable ?_ ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact (levelElevenEtaEulerProduct_re_pos hb ht).le
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact etaEulerRealIntegrand_le_exp hb ht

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

theorem etaEulerRealIntegral_lowerBound_of_two_le {b : ℝ} (hb : 2 ≤ b) :
    Real.exp (-(b * 2)) / 16 ≤ ∫ t in Ioi 0, etaEulerRealIntegrand b t :=
  etaEulerRealIntegral_lowerBound hb
    (etaEulerRealIntegrand_integrableOn (lt_of_lt_of_le (by norm_num) hb))

#print axioms etaEulerRealIntegrand_le_exp
#print axioms etaEulerRealIntegrand_integrableOn
#print axioms etaEulerRealIntegral_lowerBound
#print axioms etaEulerRealIntegral_lowerBound_of_two_le

end BSD.ElevenA1
