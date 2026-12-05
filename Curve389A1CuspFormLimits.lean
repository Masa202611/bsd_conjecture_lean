module

public import Curve389A1CuspIntegral
public import Mathlib.NumberTheory.ModularForms.QExpansion
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Data.Int.GCD
import Mathlib.NumberTheory.ModularForms.NormTrace
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-! A primitive of a weight-two cusp form has limits along finite
cusp rays and a common limit along vertical lines at infinity. -/

@[expose] public section

namespace BSD.Curve389A1

open Asymptotics Complex ConjAct Filter MeasureTheory Set UpperHalfPlane
open scoped Matrix MatrixGroups Pointwise Topology

private theorem verticalLine_im (x y : ℝ) : (verticalLine x y).im = y := by
  simp [verticalLine, add_im, mul_im]

private theorem verticalRay_coe (x : ℝ) {y : ℝ} (hy : 0 < y) :
    ((ofComplex (verticalLine x y) : ℍ) : ℂ) = verticalLine x y := by
  have hz : 0 < (verticalLine x y).im := by simpa only [verticalLine_im] using hy
  rw [ofComplex_apply_of_im_pos hz]

private theorem tendsto_verticalRay (x : ℝ) :
    Tendsto (fun t : ℝ => ofComplex (verticalLine x t)) atTop atImInfty := by
  rw [atImInfty, tendsto_comap_iff]
  refine tendsto_id.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  simp only [Function.comp_apply, ← coe_im, verticalRay_coe x ht, verticalLine_im, id_eq]

private theorem continuousOn_verticalRay (x : ℝ) :
    ContinuousOn (fun t : ℝ => ofComplex (verticalLine x t)) (Ici 1) := by
  rw [continuousOn_iff_continuous_domRestrict, continuous_induced_rng]
  have hLine : Continuous (verticalLine x) := by unfold verticalLine; fun_prop
  refine (hLine.comp continuous_subtypeVal).congr ?_
  exact fun t => (verticalRay_coe x (zero_lt_one.trans_le t.2)).symm

/-- Every weight-two cusp form of an arithmetic group has an absolutely
integrable restriction to a vertical ray, starting at height one. -/
theorem integrableOn_cuspForm_verticalRay {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic]
    (f : CuspForm Γ 2) (x : ℝ) :
    IntegrableOn (fun t : ℝ => f (ofComplex (verticalLine x t))) (Ici 1) := by
  obtain ⟨κ, hκ, hDecay⟩ := CuspFormClass.exp_decay_atImInfty' f
  have hExp : (fun t : ℝ => Real.exp (-κ * (ofComplex (verticalLine x t)).im)) =ᶠ[atTop]
      (fun t : ℝ => Real.exp (-κ * t)) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    simp only [← coe_im, verticalRay_coe x ht, verticalLine_im]
  exact integrableOn_Ici_of_exp_decay hκ
    (f.holo'.continuous.comp_continuousOn (continuousOn_verticalRay x))
    ((hDecay.comp_tendsto (tendsto_verticalRay x)).trans hExp.isBigO)

/-- A primitive of a weight-two cusp form has a finite vertical limit at
each finite cusp represented by an integral determinant-one matrix. -/
theorem exists_finiteCusp_limit_of_cuspForm {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic]
    (f : CuspForm Γ 2) (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ)
    (hFinite : (γ : GL (Fin 2) ℝ) 1 0 ≠ 0)
    {P : ℂ → ℂ}
    (hPrimitive : ∀ z ∈ upperHalfPlaneSet, HasDerivAt P (f (ofComplex z)) z) :
    ∃ L : ℂ, Tendsto (fun t : ℝ =>
      P (verticalLine (((γ : GL (Fin 2) ℝ) 0 0) / ((γ : GL (Fin 2) ℝ) 1 0)) t⁻¹))
      atTop (𝓝 L) := by
  let g : GL (Fin 2) ℝ := γ
  let a := g 0 0
  let b := g 0 1
  let c := g 1 0
  let d := g 1 1
  have hg : g.det = 1 := by
    change (Matrix.SpecialLinearGroup.mapGL ℝ γ).det = 1
    simp
  have hDet : a * d - b * c = 1 := by
    have hMatrix : (g : Matrix (Fin 2) (Fin 2) ℝ).det = 1 := congrArg Units.val hg
    simpa only [a, b, c, d, Matrix.det_fin_two] using hMatrix
  have hgPos : 0 < g.det.val := by rw [hg]; exact zero_lt_one
  have hgMem : g ∈ 𝒮ℒ := ⟨γ, rfl⟩
  let _ : (toConjAct g⁻¹ • Γ).IsArithmetic :=
    Subgroup.isArithmetic_conj_of_mem (H := 𝒮ℒ) (inv_mem hgMem)
  have hIntegrable :=
    (integrableOn_cuspForm_verticalRay (CuspForm.translate f g) (-d / c)).mul_const Complex.I
  have hEq : EqOn (cuspRayDerivative (fun z => f (ofComplex z)) a b c d)
      (fun t : ℝ => CuspForm.translate f g (ofComplex (verticalLine (-d / c) t)) * Complex.I)
      (Ici 1) := by
    intro t ht
    let z := verticalLine (-d / c) t
    let τ := ofComplex z
    have hτ : (τ : ℂ) = z := verticalRay_coe (-d / c) (zero_lt_one.trans_le ht)
    have hImage : ((g • τ : ℍ) : ℂ) = cuspChart a b c d z := by
      rw [coe_smul_of_det_pos hgPos]
      simp only [num, denom, hτ, cuspChart, a, b, c, d]
    have hOfComplex : ofComplex (cuspChart a b c d z) = g • τ := by
      rw [← hImage, ofComplex_apply]
    have hTranslate : CuspForm.translate f g τ =
        f (g • τ) * (((c : ℂ) * z + d) ^ 2)⁻¹ := by
      rw [CuspForm.coe_translate, ModularForm.slash_def]
      norm_num [σ, hg, denom, hτ, c, d, zpow_neg, ContinuousAlgEquiv.refl_apply]
    change f (ofComplex (cuspChart a b c d z)) *
      ((((c : ℂ) * z + d) ^ 2)⁻¹ * Complex.I) = CuspForm.translate f g τ * Complex.I
    rw [hOfComplex, hTranslate, mul_assoc]
  have hInt := (integrableOn_congr_fun hEq measurableSet_Ici).mpr hIntegrable
  exact ⟨_, tendsto_finiteCusp_of_integrable_ray hDet hFinite hPrimitive hInt⟩

/-- The cusp at zero used in the winding period admits a vertical primitive limit. -/
theorem exists_zeroCusp_limit_of_cuspForm {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic]
    (f : CuspForm Γ 2) {P : ℂ → ℂ}
    (hPrimitive : ∀ z ∈ upperHalfPlaneSet, HasDerivAt P (f (ofComplex z)) z) :
    ∃ L : ℂ, Tendsto (fun t : ℝ => P (verticalLine 0 t⁻¹)) atTop (𝓝 L) := by
  have hFinite : (ModularGroup.S : GL (Fin 2) ℝ) 1 0 ≠ 0 := by
    norm_num [ModularGroup.S, Matrix.SpecialLinearGroup.mapGL_coe_matrix]
  simpa [ModularGroup.S, Matrix.SpecialLinearGroup.mapGL_coe_matrix] using
    exists_finiteCusp_limit_of_cuspForm f ModularGroup.S hFinite hPrimitive

/-- Restrict the complex derivative of a primitive to a vertical line. -/
theorem hasDerivAt_primitive_vertical {f P : ℂ → ℂ} {x y : ℝ}
    (hy : 0 < y) (hP : ∀ z ∈ upperHalfPlaneSet, HasDerivAt P (f z) z) :
    HasDerivAt (fun s : ℝ => P (verticalLine x s))
      (f (verticalLine x y) * Complex.I) y := by
  have hMem : verticalLine x y ∈ upperHalfPlaneSet := by
    change 0 < (verticalLine x y).im
    rwa [verticalLine_im]
  have hLine : HasDerivAt (fun w : ℂ => (x : ℂ) + w * Complex.I) Complex.I (y : ℂ) := by
    simpa only [one_mul, id_eq] using
      (((hasDerivAt_id (y : ℂ)).mul_const Complex.I).const_add (x : ℂ))
  simpa only [Function.comp_def, verticalLine] using
    ((hP (verticalLine x y) hMem).comp (y : ℂ) hLine).comp_ofReal

private theorem hasDerivAt_primitive_horizontal {f P : ℂ → ℂ} {x y s : ℝ}
    (hy : 0 < y) (hP : ∀ z ∈ upperHalfPlaneSet, HasDerivAt P (f z) z) :
    HasDerivAt (fun t : ℝ => P (verticalLine (t * x) y))
      (f (verticalLine (s * x) y) * (x : ℂ)) s := by
  have hMem : verticalLine (s * x) y ∈ upperHalfPlaneSet := by
    change 0 < (verticalLine (s * x) y).im
    rwa [verticalLine_im]
  have hLine : HasDerivAt (fun w : ℂ => w * (x : ℂ) + (y : ℂ) * Complex.I)
      (x : ℂ) (s : ℂ) := by
    simpa only [one_mul, id_eq] using
      (((hasDerivAt_id (s : ℂ)).mul_const (x : ℂ)).add_const ((y : ℂ) * Complex.I))
  have hDeriv := hP (verticalLine (s * x) y) hMem
  rw [verticalLine, ofReal_mul] at hDeriv
  simpa only [Function.comp_def, verticalLine, ofReal_mul] using
    (hDeriv.comp (s : ℂ) hLine).comp_ofReal

private theorem norm_sub_primitive_horizontal_le {f P : ℂ → ℂ} {x y C : ℝ}
    (hy : 0 < y) (hP : ∀ z ∈ upperHalfPlaneSet, HasDerivAt P (f z) z)
    (hBound : ∀ u : ℝ, ‖f (verticalLine u y)‖ ≤ C) :
    ‖P (verticalLine x y) - P (verticalLine 0 y)‖ ≤ C * |x| := by
  have h :=
    norm_image_sub_le_of_norm_deriv_le_segment_01'
      (fun s _ => (hasDerivAt_primitive_horizontal (x := x) (s := s) hy hP).hasDerivWithinAt)
      (fun s _ => by
        rw [norm_mul, norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hBound (s * x)) (abs_nonneg x))
  simpa only [one_mul, zero_mul] using h

/-- The limit at infinity is the same on all vertical lines. The bound
on horizontal differences uses the exponential estimate uniformly in real part. -/
theorem exists_common_infty_limit_of_cuspForm {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic]
    (f : CuspForm Γ 2) {P : ℂ → ℂ}
    (hP : ∀ z ∈ upperHalfPlaneSet, HasDerivAt P (f (ofComplex z)) z) :
    ∃ L : ℂ, ∀ x : ℝ, Tendsto (fun y : ℝ => P (verticalLine x y)) atTop (𝓝 L) := by
  have hRef := tendsto_primitive_of_integrableOn_Ici
    (fun y (hy : 1 ≤ y) =>
      hasDerivAt_primitive_vertical (x := 0) (zero_lt_one.trans_le hy) hP)
    ((integrableOn_cuspForm_verticalRay f 0).mul_const Complex.I)
  refine ⟨P (verticalLine 0 1) +
    ∫ y in Ioi 1, f (ofComplex (verticalLine 0 y)) * Complex.I, fun x => ?_⟩
  obtain ⟨κ, hκ, hDecay⟩ := CuspFormClass.exp_decay_atImInfty' f
  obtain ⟨C, hC⟩ := isBigO_iff.mp hDecay
  obtain ⟨Y, hY⟩ := (atImInfty_mem _).mp hC
  have hDiff : ∀ᶠ y : ℝ in atTop,
      ‖P (verticalLine x y) - P (verticalLine 0 y)‖ ≤ C * Real.exp (-κ * y) * |x| := by
    filter_upwards [eventually_ge_atTop Y, eventually_gt_atTop (0 : ℝ)] with y hy hy₀
    refine norm_sub_primitive_horizontal_le hy₀ hP fun u => ?_
    have hu : (ofComplex (verticalLine u y)).im = y := by
      simp only [← coe_im, verticalRay_coe u hy₀, verticalLine_im]
    have h := hY (ofComplex (verticalLine u y)) (by rwa [hu])
    change ‖f (ofComplex (verticalLine u y))‖ ≤
      C * ‖Real.exp (-κ * (ofComplex (verticalLine u y)).im)‖ at h
    rw [hu, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at h
    exact h
  have hExp : Tendsto (fun y : ℝ => Real.exp (-κ * y)) atTop (𝓝 0) := by
    have hScale : Tendsto (fun y : ℝ => κ * y) atTop atTop :=
      (tendsto_const_mul_atTop_of_pos hκ).2 tendsto_id
    simpa only [Function.comp_def, neg_mul] using Real.tendsto_exp_neg_atTop_nhds_zero.comp hScale
  have hSmall : Tendsto (fun y : ℝ => P (verticalLine x y) - P (verticalLine 0 y)) atTop (𝓝 0) :=
    squeeze_zero_norm' hDiff
      (by simpa only [mul_zero, zero_mul] using (hExp.const_mul C).mul_const |x|)
  simpa only [zero_add, sub_add_cancel] using hSmall.add hRef

/-- Reducing a rational number and completing its numerator and denominator
to a determinant-one matrix supplies a chart for every finite rational cusp. -/
theorem exists_rationalCusp_limit_of_cuspForm {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic]
    (f : CuspForm Γ 2) (q : ℚ) {P : ℂ → ℂ}
    (hP : ∀ z ∈ upperHalfPlaneSet, HasDerivAt P (f (ofComplex z)) z) :
    ∃ L : ℂ, Tendsto (fun y : ℝ => P (verticalLine (q : ℝ) y⁻¹)) atTop (𝓝 L) := by
  let a : ℤ := q.num
  let c : ℤ := q.den
  have hGcd : Int.gcd a c = 1 := by
    rw [Int.gcd_def]
    simpa only [a, c, Int.natAbs_natCast] using q.reduced
  let d := Int.gcdA a c
  let b := -Int.gcdB a c
  have hBezout := Int.gcd_eq_gcd_ab a c
  rw [hGcd, Nat.cast_one] at hBezout
  let γ : Matrix.SpecialLinearGroup (Fin 2) ℤ := ⟨!![a, b; c, d], by
    rw [Matrix.det_fin_two_of]
    dsimp [b, d]
    linear_combination -hBezout⟩
  have ha : (γ : GL (Fin 2) ℝ) 0 0 = (q.num : ℝ) := by
    change ((Matrix.SpecialLinearGroup.mapGL ℝ γ : GL (Fin 2) ℝ) :
        Matrix (Fin 2) (Fin 2) ℝ) 0 0 = _
    rw [Matrix.SpecialLinearGroup.mapGL_coe_matrix]
    rfl
  have hc : (γ : GL (Fin 2) ℝ) 1 0 = (q.den : ℝ) := by
    change ((Matrix.SpecialLinearGroup.mapGL ℝ γ : GL (Fin 2) ℝ) :
        Matrix (Fin 2) (Fin 2) ℝ) 1 0 = _
    rw [Matrix.SpecialLinearGroup.mapGL_coe_matrix]
    change (c : ℝ) = (q.den : ℝ)
    exact Int.cast_natCast q.den
  have hFinite : (γ : GL (Fin 2) ℝ) 1 0 ≠ 0 := by
    rw [hc]
    exact_mod_cast q.den_nz
  simpa only [ha, hc, ← Rat.cast_def] using
    exists_finiteCusp_limit_of_cuspForm f γ hFinite hP

/-- The same primitive supplies all the endpoint values required by the
winding certificate, subject to the separate compatibility with edge periods. -/
theorem exists_verticalCuspLimits_of_cuspForm {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic]
    (f : CuspForm Γ 2) {P : ℂ → ℂ}
    (hP : ∀ z ∈ upperHalfPlaneSet, HasDerivAt P (f (ofComplex z)) z) :
    ∃ potential : ℤ × ℤ → ℂ, VerticalCuspLimits P potential := by
  classical
  obtain ⟨L, hInfty⟩ := exists_common_infty_limit_of_cuspForm f hP
  have hFinite (u : ℤ × ℤ) :
      ∃ L : ℂ, Tendsto (fun y : ℝ => P (verticalLine ((u.1 : ℝ) / u.2) y⁻¹)) atTop (𝓝 L) := by
    simpa only [Rat.cast_div, Rat.cast_intCast] using
      exists_rationalCusp_limit_of_cuspForm f ((u.1 : ℚ) / u.2) hP
  let potential (u : ℤ × ℤ) := if u.2 = 0 then L else (hFinite u).choose
  refine ⟨potential, ⟨?_, ?_⟩⟩
  · intro u hu
    simpa only [potential, ite_eq_right hu] using (hFinite u).choose_spec
  · intro u hu _ x
    simpa only [potential, ite_eq_left hu] using hInfty x

#print axioms hasDerivAt_primitive_vertical
#print axioms integrableOn_cuspForm_verticalRay
#print axioms exists_finiteCusp_limit_of_cuspForm
#print axioms exists_zeroCusp_limit_of_cuspForm
#print axioms exists_common_infty_limit_of_cuspForm
#print axioms exists_rationalCusp_limit_of_cuspForm
#print axioms exists_verticalCuspLimits_of_cuspForm

end BSD.Curve389A1
