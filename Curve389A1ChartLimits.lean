module

public import Curve389A1PeriodInvariance
import Mathlib.NumberTheory.ModularForms.NormTrace
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! A cusp limit calculated along a vertical approach is also the limit
along any fixed vertical line in an integral cusp chart. -/

@[expose] public section

namespace BSD.Curve389A1

open Complex ConjAct Filter Set UpperHalfPlane
open scoped MatrixGroups Pointwise Topology

private theorem chart_deriv_of_cuspForm {Γ : Subgroup (GL (Fin 2) ℝ)}
    (f : CuspForm Γ 2) (g : GL (Fin 2) ℝ) (hdet : g.det = 1) {P : ℂ → ℂ}
    (hP : ∀ z ∈ upperHalfPlaneSet, HasDerivAt P (f (ofComplex z)) z) :
    ∀ z ∈ upperHalfPlaneSet,
      HasDerivAt (fun w => P (cuspChart (g 0 0) (g 0 1) (g 1 0) (g 1 1) w))
        (CuspForm.translate f g (ofComplex z)) z := by
  intro z hz
  let τ : ℍ := ⟨z, hz⟩
  have hMat : (g : Matrix (Fin 2) (Fin 2) ℝ).det = 1 := congrArg Units.val hdet
  have hDet' : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    simpa only [Matrix.det_fin_two] using hMat
  have hPos : 0 < g.det.val := by rw [hdet]; exact zero_lt_one
  have hDen : (↑(g 1 0) : ℂ) * z + ↑(g 1 1) ≠ 0 := denom_ne_zero g τ
  have hImage : ((g • τ : ℍ) : ℂ) = cuspChart (g 0 0) (g 0 1) (g 1 0) (g 1 1) z := by
    rw [coe_smul_of_det_pos hPos]
    rfl
  have hMem : cuspChart (g 0 0) (g 0 1) (g 1 0) (g 1 1) z ∈ upperHalfPlaneSet :=
    hImage ▸ (g • τ).im_pos
  have hD := (hP _ hMem).comp z (hasDerivAt_cuspChart hDet' hDen)
  have hTranslate : CuspForm.translate f g (ofComplex z) =
      f (ofComplex (cuspChart (g 0 0) (g 0 1) (g 1 0) (g 1 1) z)) *
        (((↑(g 1 0) : ℂ) * z + ↑(g 1 1)) ^ 2)⁻¹ := by
    have hτ : ofComplex z = τ := ofComplex_apply τ
    rw [hτ, ← hImage, ofComplex_apply, CuspForm.coe_translate, ModularForm.slash_def]
    norm_num [σ, hdet, denom, zpow_neg, ContinuousAlgEquiv.refl_apply, τ]
  rw [hTranslate]
  exact hD

/-- The primitive along the image of any fixed vertical line has the
previously constructed endpoint value at the cusp in the first column. -/
theorem tendsto_cuspPotential_along_chart {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic]
    (f : CuspForm Γ 2) (γ : SL(2, ℤ)) (x : ℝ) {P : ℂ → ℂ}
    (hP : ∀ z ∈ upperHalfPlaneSet, HasDerivAt P (f (ofComplex z)) z)
    {potential : ℤ × ℤ → ℂ} (hLimits : VerticalCuspLimits P potential) :
    Tendsto (fun t : ℝ => P ((γ • ofComplex (verticalLine x t) : ℍ) : ℂ))
      atTop (𝓝 (potential (γ 0 0, γ 1 0))) := by
  let g : GL (Fin 2) ℝ := γ
  let a : ℝ := (γ 0 0 : ℝ)
  let b : ℝ := (γ 0 1 : ℝ)
  let c : ℝ := (γ 1 0 : ℝ)
  let d : ℝ := (γ 1 1 : ℝ)
  let Q : ℂ → ℂ := fun z => P (cuspChart a b c d z)
  have hg : g.det = 1 := by
    change (Matrix.SpecialLinearGroup.mapGL ℝ γ).det = 1
    simp
  have hPos : 0 < g.det.val := by rw [hg]; exact zero_lt_one
  have hInt : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
    simpa only [Matrix.det_fin_two] using γ.2
  have hDet : a * d - b * c = 1 := by
    dsimp [a, b, c, d]
    exact_mod_cast hInt
  have hgMem : g ∈ 𝒮ℒ := ⟨γ, rfl⟩
  let _ : (toConjAct g⁻¹ • Γ).IsArithmetic :=
    Subgroup.isArithmetic_conj_of_mem (H := 𝒮ℒ) (inv_mem hgMem)
  have hQ : ∀ z ∈ upperHalfPlaneSet,
      HasDerivAt Q (CuspForm.translate f g (ofComplex z)) z :=
    chart_deriv_of_cuspForm f g hg hP
  obtain ⟨L, hL⟩ := exists_common_infty_limit_of_cuspForm (CuspForm.translate f g) hQ
  have hIdentify : L = potential (γ 0 0, γ 1 0) := by
    by_cases hc : γ 1 0 = 0
    · have ha : γ 0 0 ≠ 0 := by intro ha; simp [hc, ha] at hInt
      have hcz : c = 0 := by simp [c, hc]
      have had : a * d = 1 := by simpa only [hcz, mul_zero, zero_mul, sub_zero] using hDet
      have hd : d ≠ 0 := by intro hd; simp [hd] at had
      have hScale : 0 < a / d := by
        have heq : a / d = (d⁻¹)^2 := by
          rw [inv_pow]
          field_simp
          nlinarith
        rw [heq]
        exact sq_pos_of_ne_zero (inv_ne_zero hd)
      have hTime : Tendsto (fun t : ℝ => (a / d) * t) atTop atTop :=
        (tendsto_const_mul_atTop_of_pos hScale).2 tendsto_id
      have hCanon := (hLimits.atInfinity (γ 0 0, γ 1 0) hc ha (b / d)).comp hTime
      apply tendsto_nhds_unique (hL 0)
      refine hCanon.congr' (Eventually.of_forall fun t => ?_)
      change P (verticalLine (b / d) ((a / d) * t)) = Q (verticalLine 0 t)
      have hChart : cuspChart a b c d (verticalLine 0 t) =
          verticalLine (b / d) ((a / d) * t) := by
        simp only [cuspChart, verticalLine, hcz, ofReal_zero, zero_mul, zero_add,
          ofReal_div, ofReal_mul]
        have hd' : (d : ℂ) ≠ 0 := ofReal_ne_zero.mpr hd
        field_simp
        ring
      simp only [Q, hChart]
    · have hcn : c ≠ 0 := by dsimp [c]; exact_mod_cast hc
      have hTime : Tendsto (fun t : ℝ => c ^ 2 * t) atTop atTop :=
        (tendsto_const_mul_atTop_of_pos (sq_pos_of_ne_zero hcn)).2 tendsto_id
      have hCanon := (hLimits.atRational (γ 0 0, γ 1 0) hc).comp hTime
      apply tendsto_nhds_unique (hL (-d / c))
      refine hCanon.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      change P (verticalLine (a / c) (c ^ 2 * t)⁻¹) = Q (verticalLine (-d / c) t)
      simp only [Q, cuspChart_verticalLine hDet hcn ht.ne']
  rw [← hIdentify]
  refine (hL x).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  have hIm : 0 < (verticalLine x t).im := by simpa [verticalLine, add_im, mul_im] using ht
  change P (cuspChart a b c d (verticalLine x t)) = P ((g • ofComplex (verticalLine x t) : ℍ) : ℂ)
  rw [coe_smul_of_det_pos hPos, ofComplex_apply_of_im_pos hIm]
  rfl

#print axioms tendsto_cuspPotential_along_chart

end BSD.Curve389A1
