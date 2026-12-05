module

public import Curve389A1CuspFormLimits
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Convex
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

/-! The weight-two transformation law makes the change of a primitive
under a modular substitution constant on the upper half plane. -/

@[expose] public section

namespace BSD.Curve389A1

open Complex Filter Set UpperHalfPlane
open scoped Topology

/-- The primitive changes by a constant under any element of a determinant-one
group for which the underlying cusp form has weight two. -/
theorem primitive_sub_eqOn_const {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.HasDetOne]
    (f : CuspForm Γ 2) {g : GL (Fin 2) ℝ} (hg : g ∈ Γ)
    {P : ℂ → ℂ}
    (hP : ∀ z ∈ upperHalfPlaneSet, HasDerivAt P (f (ofComplex z)) z) :
    let shift : ℂ → ℂ := fun z => P (cuspChart (g 0 0) (g 0 1) (g 1 0) (g 1 1) z) - P z
    EqOn shift (fun _ => shift Complex.I) upperHalfPlaneSet := by
  let shift : ℂ → ℂ := fun z => P (cuspChart (g 0 0) (g 0 1) (g 1 0) (g 1 1) z) - P z
  change EqOn shift (fun _ => shift Complex.I) upperHalfPlaneSet
  have hdet := Subgroup.HasDetOne.det_eq hg
  have hMatrix : (g : Matrix (Fin 2) (Fin 2) ℝ).det = 1 := congrArg Units.val hdet
  have hdet' : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    simpa only [Matrix.det_fin_two] using hMatrix
  have hPos : 0 < g.det.val := by rw [hdet]; exact zero_lt_one
  have hDeriv : ∀ z ∈ upperHalfPlaneSet, HasDerivAt shift 0 z := by
    intro z hz
    let τ : ℍ := ⟨z, hz⟩
    have hDen : denom g z ≠ 0 := denom_ne_zero g τ
    have hDenChart : (↑(g 1 0) : ℂ) * z + ↑(g 1 1) ≠ 0 := hDen
    have hDerivChart := hasDerivAt_cuspChart hdet' hDenChart
    have hImage : ((g • τ : ℍ) : ℂ) = cuspChart (g 0 0) (g 0 1) (g 1 0) (g 1 1) z := by
      rw [coe_smul_of_det_pos hPos]
      rfl
    have hImageMem : cuspChart (g 0 0) (g 0 1) (g 1 0) (g 1 1) z ∈ upperHalfPlaneSet :=
      hImage ▸ (g • τ).im_pos
    have hTrans := (hP _ hImageMem).comp z hDerivChart
    have hWt : f (g • τ) = (denom g z) ^ 2 * f τ := by
      simpa using SlashInvariantForm.slash_action_eqn'' f hg τ
    have hSlope : f (ofComplex (cuspChart (g 0 0) (g 0 1) (g 1 0) (g 1 1) z)) *
        (((↑(g 1 0) : ℂ) * z + ↑(g 1 1)) ^ 2)⁻¹ = f (ofComplex z) := by
      change f (ofComplex (cuspChart (g 0 0) (g 0 1) (g 1 0) (g 1 1) z)) *
        ((denom g z) ^ 2)⁻¹ = f (ofComplex (τ : ℂ))
      rw [← hImage, ofComplex_apply, ofComplex_apply, hWt, mul_comm ((denom g z) ^ 2),
        mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hDen), mul_one]
    have hTrans' : HasDerivAt (fun w =>
        P (cuspChart (g 0 0) (g 0 1) (g 1 0) (g 1 1) w)) (f (ofComplex z)) z := by
      rw [← hSlope]
      exact hTrans
    change HasDerivAt ((fun w : ℂ =>
      P (cuspChart (g 0 0) (g 0 1) (g 1 0) (g 1 1) w)) - P) 0 z
    simpa only [sub_self] using hTrans'.sub (hP z hz)
  apply isOpen_upperHalfPlaneSet.eqOn_of_deriv_eq (convex_halfSpace_im_gt 0).isPreconnected
    (fun z hz => (hDeriv z hz).differentiableAt.differentiableWithinAt)
    (differentiableOn_const _)
  · intro z hz
    rw [(hDeriv z hz).deriv, deriv_const]
  · change 0 < Complex.I.im
    rw [Complex.I_im]
    exact zero_lt_one
  · rfl

/-- A constant change of primitive gives the same change at a boundary
point whenever both parametrized limits exist. -/
theorem primitive_endpoint_shift_of_tendsto {ι : Type*} {l : Filter ι} [NeBot l]
    {z : ι → ℂ} {P Q : ℂ → ℂ} {K a b : ℂ}
    (hShift : EqOn (fun w => Q w - P w) (fun _ => K) upperHalfPlaneSet)
    (hIn : ∀ᶠ t in l, z t ∈ upperHalfPlaneSet)
    (hP : Tendsto (fun t => P (z t)) l (𝓝 a))
    (hQ : Tendsto (fun t => Q (z t)) l (𝓝 b)) :
    b - a = K := by
  have hEq : (fun t => Q (z t) - P (z t)) =ᶠ[l] fun _ => K :=
    hIn.mono fun _ ht => hShift ht
  exact tendsto_nhds_unique (hQ.sub hP) (tendsto_const_nhds.congr' hEq.symm)

/-- A common additive shift cancels in the oriented difference between two
endpoints. The two endpoints may use different approach filters. -/
theorem period_eq_of_endpoint_shifts {a b a' b' K : ℂ}
    (ha : a' - a = K) (hb : b' - b = K) : b' - a' = b - a := by
  calc
    b' - a' = (b' - b) - (a' - a) + (b - a) := by abel
    _ = b - a := by rw [ha, hb, sub_self, zero_add]

#print axioms primitive_sub_eqOn_const
#print axioms primitive_endpoint_shift_of_tendsto
#print axioms period_eq_of_endpoint_shifts

end BSD.Curve389A1
