module

public import Curve389A1CuspIntegral
public import Mathlib.NumberTheory.ModularForms.QExpansion
import Mathlib.NumberTheory.ModularForms.NormTrace
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum

/-! For a weight-two cusp form, the slash translate in a determinant-one
cusp chart supplies the exponential decay needed for the vertical limit. -/

@[expose] public section

namespace BSD.Curve389A1

open Asymptotics Complex ConjAct Filter MeasureTheory Set UpperHalfPlane
open scoped MatrixGroups Pointwise Topology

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

#print axioms integrableOn_cuspForm_verticalRay
#print axioms exists_finiteCusp_limit_of_cuspForm
#print axioms exists_zeroCusp_limit_of_cuspForm

end BSD.Curve389A1
