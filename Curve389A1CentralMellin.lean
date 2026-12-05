module

public import Curve389A1LabeledPeriods
public import Curve389A1MellinBound
public import CuspFormPrimitive
public import Mathlib.NumberTheory.ModularForms.LFunction
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Topology.Algebra.Order.Field

/-! The central Mellin value is the vertical cusp period divided by `I`. -/

@[expose] public section

namespace BSD.Curve389A1

open Complex Filter MeasureTheory Set UpperHalfPlane
open scoped Topology

/-- The fundamental theorem on the positive imaginary axis connects both
cusp endpoints to Mathlib's completed central value. -/
theorem cuspPotential_sub_eq_completed_one {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic]
    (f : CuspForm Γ 2) {P : ℂ → ℂ} {potential : ℤ × ℤ → ℂ}
    (hP : ∀ z ∈ upperHalfPlaneSet, HasDerivAt P (f (ofComplex z)) z)
    (hLimits : VerticalCuspLimits P potential) :
    potential (1, 0) - potential (0, 1) = ModularForm.Λ (by decide : (0 : ℤ) < 2) f 1 * I := by
  have hk : (0 : ℤ) < 2 := by decide
  let g : ℝ → ℂ := fun t => f (ofComplex (verticalLine 0 t))
  let q : ℝ → ℂ := fun t => P (verticalLine 0 t)
  have hM := (CuspForm.isStrongFEPair hk f).hasMellin 1
  have hResult : HasMellin g 1 (ModularForm.Λ hk f 1) := by
    simpa [ModularForm.weakFEPair, ModularForm.Λ, g, verticalLine, mul_comm] using hM
  have hInt : IntegrableOn g (Ioi 0) := by
    simpa [MellinConvergent] using hResult.1
  have hInt' : IntegrableOn (fun t => g t * I) (Ioi 0) := hInt.mul_const I
  have hValue : (∫ t in Ioi (0 : ℝ), g t) = ModularForm.Λ hk f 1 := by
    simpa [mellin] using hResult.2
  have hInfinity : Tendsto q atTop (𝓝 (potential (1, 0))) :=
    hLimits.atInfinity (1, 0) rfl (by decide) 0
  have h0inv := hLimits.atRational (0, 1) (by decide)
  have h0 : Tendsto q (𝓝[>] (0 : ℝ)) (𝓝 (potential (0, 1))) := by
    simpa [q, Function.comp_def] using h0inv.comp tendsto_inv_nhdsGT_zero
  have hIntegralTop {a : ℝ} (ha : 0 < a) :
      (∫ t in Ioi a, g t * I) = potential (1, 0) - q a := by
    exact integral_Ioi_of_hasDerivAt_of_tendsto'
      (fun t ht => hasDerivAt_primitive_vertical (x := 0) (ha.trans_le ht) hP)
      (hInt'.mono_set (Ioi_subset_Ioi ha.le)) hInfinity
  have hCover : AECover (volume.restrict (Ioi (0 : ℝ))) (𝓝[>] (0 : ℝ)) Ioi :=
    aecover_Ioi_of_Ioi (tendsto_id.mono_right nhdsWithin_le_nhds)
  have hPositive : ∀ᶠ a : ℝ in 𝓝[>] (0 : ℝ), 0 < a := self_mem_nhdsWithin
  have hIntegralLimit : Tendsto (fun a : ℝ => ∫ t in Ioi a, g t * I) (𝓝[>] (0 : ℝ))
      (𝓝 (∫ t in Ioi (0 : ℝ), g t * I)) := by
    refine (hCover.integral_tendsto_of_countably_generated hInt').congr' ?_
    filter_upwards [hPositive] with a ha
    rw [Measure.restrict_restrict_of_subset (Ioi_subset_Ioi ha.le)]
  have hPeriod := tendsto_nhds_unique hIntegralLimit
    ((h0.const_sub (potential (1, 0))).congr' (by
      filter_upwards [hPositive] with a ha
      exact (hIntegralTop ha).symm))
  rw [integral_mul_const, hValue] at hPeriod
  exact hPeriod.symm

/-- The winding certificate gives the central vanishing of a weight-two
level-389 cusp form from its functional Hecke equation. -/
theorem cuspΛ_one_eq_zero_of_hecke_equation (f : CuspForm level389Group 2)
    (hEigen : ∀ z ∈ upperHalfPlaneSet, let F := fun w : ℂ => f (ofComplex w)
      2 * F z + (2 * F (2 * z) + (F (z / 2) / 2 + F ((z + 1) / 2) / 2)) = 0) :
    ModularForm.Λ (by decide : (0 : ℤ) < 2) f 1 = 0 := by
  obtain ⟨_, hP⟩ := f.exists_complexPrimitive
  obtain ⟨potential, hLimits, hZero⟩ := exists_cuspPotential_with_central_period_zero f hP hEigen
  have hPeriod := cuspPotential_sub_eq_completed_one f hP hLimits
  rw [hZero, sub_self, eq_comm, mul_eq_zero] at hPeriod
  exact hPeriod.resolve_right I_ne_zero

/-- Removing the Archimedean factor preserves central vanishing. -/
theorem cuspL_one_eq_zero_of_hecke_equation (f : CuspForm level389Group 2)
    (hEigen : ∀ z ∈ upperHalfPlaneSet, let F := fun w : ℂ => f (ofComplex w)
      2 * F z + (2 * F (2 * z) + (F (z / 2) / 2 + F ((z + 1) / 2) / 2)) = 0) :
    ModularForm.L (by decide : (0 : ℤ) < 2) f 1 = 0 := by
  rw [ModularForm.L_apply_of_ne_zero _ _ one_ne_zero,
    cuspΛ_one_eq_zero_of_hecke_equation f hEigen, zero_mul]

/-- Mathlib's Archimedean completion with the conductor factor, normalized
by a constant so its value at the center is unchanged. -/
noncomputable def conductorCompleted (f : CuspForm level389Group 2) (s : ℂ) : ℂ :=
  Complex.exp ((s - 1) * ((Real.log 389 / 2 : ℝ) : ℂ)) *
    ModularForm.Λ (by decide : (0 : ℤ) < 2) f s

/-- The Hecke equation supplies central vanishing. Even symmetry and an
order upper bound for the conductor-completed function force order two. -/
theorem analyticOrderAt_eq_two_of_hecke_equation (f : CuspForm level389Group 2)
    (hEigen : ∀ z ∈ upperHalfPlaneSet, let F := fun w : ℂ => f (ofComplex w)
      2 * F z + (2 * F (2 * z) + (F (z / 2) / 2 + F ((z + 1) / 2) / 2)) = 0)
    (hEven : (fun s => conductorCompleted f (2 - s)) =ᶠ[𝓝 1] conductorCompleted f)
    (hUpper : analyticOrderAt (conductorCompleted f) 1 ≤ 2) :
    analyticOrderAt (conductorCompleted f) 1 = 2 := by
  have hk : (0 : ℤ) < 2 := by decide
  have hScale : Differentiable ℂ (fun s : ℂ =>
      Complex.exp ((s - 1) * ((Real.log 389 / 2 : ℝ) : ℂ))) :=
    (differentiable_id.sub_const (1 : ℂ)).mul_const _ |>.cexp
  exact analyticOrderAt_eq_two_of_even_center_zero
    ((hScale.mul (CuspForm.differentiable_Λ hk f)).analyticAt 1) hEven
    (by simp [conductorCompleted, cuspΛ_one_eq_zero_of_hecke_equation f hEigen]) hUpper

#print axioms cuspPotential_sub_eq_completed_one
#print axioms cuspΛ_one_eq_zero_of_hecke_equation
#print axioms cuspL_one_eq_zero_of_hecke_equation
#print axioms analyticOrderAt_eq_two_of_hecke_equation

end BSD.Curve389A1
