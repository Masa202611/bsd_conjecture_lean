module

public import Curve389A1CuspLimits
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Asymptotics
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! A determinant-one cusp chart changes a finite vertical cusp limit
into the limit of a primitive on a ray to infinity. Absolute convergence
of the transformed integral supplies the endpoint value. -/

@[expose] public section

namespace BSD.Curve389A1

open Asymptotics Complex Filter MeasureTheory Set UpperHalfPlane
open scoped Topology Interval

noncomputable def cuspChart (a b c d : ℝ) (z : ℂ) : ℂ :=
  ((a : ℂ) * z + (b : ℂ)) / ((c : ℂ) * z + (d : ℂ))

/-- A vertical ray above `-d/c` is carried to the vertical approach to
`a/c`. The heights are related by the reciprocal `1/(c²y)`. -/
theorem cuspChart_verticalLine {a b c d y : ℝ} (hDet : a * d - b * c = 1)
    (hc : c ≠ 0) (hy : y ≠ 0) :
    cuspChart a b c d (verticalLine (-d / c) y) =
      verticalLine (a / c) (c ^ 2 * y)⁻¹ := by
  have hc' : (c : ℂ) ≠ 0 := ofReal_ne_zero.mpr hc
  have hy' : (y : ℂ) ≠ 0 := ofReal_ne_zero.mpr hy
  have hDet' : (a : ℂ) * d - (b : ℂ) * c = 1 := by exact_mod_cast hDet
  have hDetDiv : (a : ℂ) * d / c - b = 1 / c := by
    field_simp
    linear_combination hDet'
  have hDen : (c : ℂ) * verticalLine (-d / c) y + d =
      (c : ℂ) * y * Complex.I := by
    simp only [verticalLine, ofReal_div, ofReal_neg]
    field_simp
    ring
  have hNum : (a : ℂ) * verticalLine (-d / c) y + b =
      (a : ℂ) * y * Complex.I - 1 / c := by
    simp only [verticalLine, ofReal_div, ofReal_neg]
    linear_combination -hDetDiv
  have hBase : ((a : ℂ) / c) * ((c : ℂ) * y * Complex.I) =
      (a : ℂ) * y * Complex.I := by
    field_simp
  have hHeight : (((c : ℂ) ^ 2 * y)⁻¹ * Complex.I) *
      ((c : ℂ) * y * Complex.I) = -1 / c := by
    calc
      _ = ((c : ℂ) ^ 2 * y)⁻¹ * ((c : ℂ) * y) * Complex.I ^ 2 := by ring
      _ = _ := by
        rw [I_sq]
        field_simp
  rw [cuspChart, hDen, hNum]
  apply (div_eq_iff (mul_ne_zero (mul_ne_zero hc' hy') I_ne_zero)).2
  simp only [verticalLine, ofReal_div, ofReal_inv, ofReal_mul, ofReal_pow, add_mul,
    hBase, hHeight, sub_eq_add_neg, neg_div]

/-- The derivative of a determinant-one fractional linear transformation. -/
theorem hasDerivAt_cuspChart {a b c d : ℝ} {z : ℂ}
    (hDet : a * d - b * c = 1) (hz : (c : ℂ) * z + d ≠ 0) :
    HasDerivAt (cuspChart a b c d) (((c : ℂ) * z + d) ^ 2)⁻¹ z := by
  have hNum := ((hasDerivAt_id z).const_mul (a : ℂ)).add_const (b : ℂ)
  have hDen := ((hasDerivAt_id z).const_mul (c : ℂ)).add_const (d : ℂ)
  have hDet' : (a : ℂ) * d - (b : ℂ) * c = 1 := by exact_mod_cast hDet
  have hNumDeriv : (a : ℂ) * ((c : ℂ) * z + d) -
      ((a : ℂ) * z + b) * (c : ℂ) = 1 := by
    linear_combination hDet'
  change HasDerivAt
    ((fun w : ℂ => (a : ℂ) * w + (b : ℂ)) / (fun w : ℂ => (c : ℂ) * w + (d : ℂ)))
    (((c : ℂ) * z + d) ^ 2)⁻¹ z
  simpa only [id_eq, mul_one, hNumDeriv, one_div] using hNum.div hDen hz

/-- The fundamental theorem of calculus identifies the limit of a primitive
with its initial value plus the absolutely convergent tail integral. -/
theorem tendsto_primitive_of_integrableOn_Ici {F g : ℝ → ℂ} {a : ℝ}
    (hDeriv : ∀ t ∈ Ici a, HasDerivAt F (g t) t)
    (hInt : IntegrableOn g (Ici a)) :
    Tendsto F atTop (𝓝 (F a + ∫ t in Ioi a, g t)) := by
  have hTail := intervalIntegral_tendsto_integral_Ioi a
    (hInt.mono_set Ioi_subset_Ici_self) (tendsto_id (α := ℝ))
  refine (hTail.const_add (F a)).congr' ?_
  filter_upwards [eventually_ge_atTop a] with t ht
  have hSub : ∫ s in a..t, g s = F t - F a := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · rw [uIcc_of_le ht]
      exact fun s hs => hDeriv s hs.1
    · exact (hInt.mono_set (show uIcc a t ⊆ Ici a by
        rw [uIcc_of_le ht]
        exact fun _ hs => hs.1)).intervalIntegrable
  simp [hSub]

/-- An exponential bound on the ray is sufficient for absolute convergence
of the transformed integral. -/
theorem integrableOn_Ici_of_exp_decay {g : ℝ → ℂ} {a κ : ℝ} (hκ : 0 < κ)
    (hCont : ContinuousOn g (Ici a))
    (hDecay : g =O[atTop] fun t : ℝ => Real.exp (-κ * t)) :
    IntegrableOn g (Ici a) :=
  (hCont.locallyIntegrableOn measurableSet_Ici).integrableOn_of_isBigO_atTop hDecay
    ⟨Ioi a, Ioi_mem_atTop a, integrableOn_exp_mul_Ioi (neg_neg_of_pos hκ) a⟩

/-- The derivative of a primitive along the ray above `-d/c`, including
the weight-two denominator from the change of variable. -/
noncomputable def cuspRayDerivative (f : ℂ → ℂ) (a b c d : ℝ) (t : ℝ) : ℂ :=
  let z := verticalLine (-d / c) t
  f (cuspChart a b c d z) * ((((c : ℂ) * z + (d : ℂ)) ^ 2)⁻¹ * Complex.I)

private theorem hasDerivAt_cuspRay {P f : ℂ → ℂ} {a b c d t : ℝ}
    (hDet : a * d - b * c = 1) (hc : c ≠ 0) (ht : 0 < t)
    (hPrimitive : ∀ z ∈ upperHalfPlaneSet, HasDerivAt P (f z) z) :
    HasDerivAt (fun s : ℝ => P (cuspChart a b c d (verticalLine (-d / c) s)))
      (cuspRayDerivative f a b c d t) t := by
  let z := verticalLine (-d / c) t
  have hz : (c : ℂ) * z + d ≠ 0 := by
    have hIm : ((c : ℂ) * z + d).im = c * t := by
      simp [z, verticalLine, add_im, mul_im]
    intro h
    rw [h, zero_im] at hIm
    exact (mul_ne_zero hc ht.ne') hIm.symm
  have hImage : cuspChart a b c d z ∈ upperHalfPlaneSet := by
    rw [show z = verticalLine (-d / c) t from rfl, cuspChart_verticalLine hDet hc ht.ne']
    change 0 < (verticalLine (a / c) (c ^ 2 * t)⁻¹).im
    simpa only [verticalLine, add_im, mul_im, ofReal_im, ofReal_re, Complex.I_im, Complex.I_re,
      mul_one, mul_zero, add_zero, zero_add] using
      inv_pos.mpr (mul_pos (sq_pos_of_ne_zero hc) ht)
  have hChart := (hPrimitive (cuspChart a b c d z) hImage).comp z
    (hasDerivAt_cuspChart hDet hz)
  have hLine : HasDerivAt (fun w : ℂ => (↑(-d / c : ℝ) : ℂ) + w * Complex.I)
      Complex.I (t : ℂ) := by
    simpa only [one_mul, id_eq] using
      (((hasDerivAt_id (t : ℂ)).mul_const Complex.I).const_add (↑(-d / c : ℝ) : ℂ))
  simpa only [Function.comp_def, verticalLine, cuspRayDerivative, z, mul_assoc] using
    (hChart.comp (t : ℂ) hLine).comp_ofReal

/-- Absolute convergence on the transformed ray gives the vertical cusp
limit at the finite cusp `a/c`. -/
theorem tendsto_finiteCusp_of_integrable_ray {P f : ℂ → ℂ} {a b c d : ℝ}
    (hDet : a * d - b * c = 1) (hc : c ≠ 0)
    (hPrimitive : ∀ z ∈ upperHalfPlaneSet, HasDerivAt P (f z) z)
    (hInt : IntegrableOn (cuspRayDerivative f a b c d) (Ici 1)) :
    Tendsto (fun t : ℝ => P (verticalLine (a / c) t⁻¹)) atTop
      (𝓝 (P (cuspChart a b c d (verticalLine (-d / c) 1)) +
        ∫ t in Ioi 1, cuspRayDerivative f a b c d t)) := by
  have hLimit := tendsto_primitive_of_integrableOn_Ici
    (fun t (ht : 1 ≤ t) => hasDerivAt_cuspRay hDet hc (lt_of_lt_of_le zero_lt_one ht) hPrimitive)
    hInt
  have hc₂ := sq_pos_of_ne_zero hc
  have hTime : Tendsto (fun t : ℝ => t / c ^ 2) atTop atTop :=
    (tendsto_div_const_atTop_of_pos hc₂).2 tendsto_id
  refine (hLimit.comp hTime).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  have hHeight : c ^ 2 * (t / c ^ 2) = t := by field_simp
  simp only [Function.comp_apply, cuspChart_verticalLine hDet hc (div_pos ht hc₂).ne', hHeight]

#print axioms cuspChart_verticalLine
#print axioms tendsto_primitive_of_integrableOn_Ici
#print axioms integrableOn_Ici_of_exp_decay
#print axioms tendsto_finiteCusp_of_integrable_ray

end BSD.Curve389A1
