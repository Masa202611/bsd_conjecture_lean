module

public import Curve389A1ChartLimits
public import Curve389A1ProjectiveCosets
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! An oriented difference of cusp potentials depends only on the label
computed by the conductor-389 winding certificate. -/

@[expose] public section

namespace BSD.Curve389A1

open Complex Filter Set UpperHalfPlane
open scoped Matrix MatrixGroups Topology

abbrev level389Group : Subgroup (GL (Fin 2) ℝ) :=
  CongruenceSubgroup.Gamma0 389

private noncomputable def primitiveShift (P : ℂ → ℂ) (g : GL (Fin 2) ℝ) : ℂ :=
  P (cuspChart (g 0 0) (g 0 1) (g 1 0) (g 1 1) Complex.I) - P Complex.I

private theorem cuspPotential_shift_of_left_mul (f : CuspForm level389Group 2)
    {P : ℂ → ℂ} (hP : ∀ z ∈ upperHalfPlaneSet, HasDerivAt P (f (ofComplex z)) z)
    {potential : ℤ × ℤ → ℂ} (hLimits : VerticalCuspLimits P potential)
    {δ : SL(2, ℤ)} (hδ : δ ∈ CongruenceSubgroup.Gamma0 389) (A : SL(2, ℤ)) :
    potential ((δ * A) 0 0, (δ * A) 1 0) - potential (A 0 0, A 1 0) =
      primitiveShift P (δ : GL (Fin 2) ℝ) := by
  let g : GL (Fin 2) ℝ := δ
  have hg : g ∈ level389Group := ⟨δ, hδ, rfl⟩
  have hdet : g.det = 1 := Subgroup.HasDetOne.det_eq hg
  have hPos : 0 < g.det.val := by rw [hdet]; exact zero_lt_one
  let z : ℝ → ℂ := fun t => ((A • ofComplex (verticalLine 0 t) : ℍ) : ℂ)
  let Q : ℂ → ℂ := fun w => P (cuspChart (g 0 0) (g 0 1) (g 1 0) (g 1 1) w)
  have hShift : EqOn (fun w => Q w - P w) (fun _ => primitiveShift P g) upperHalfPlaneSet :=
    primitive_sub_eqOn_const f hg hP
  have hIn : ∀ᶠ t in atTop, z t ∈ upperHalfPlaneSet :=
    Eventually.of_forall fun t => (A • ofComplex (verticalLine 0 t) : ℍ).im_pos
  have hTrans : Tendsto (fun t => Q (z t)) atTop
      (𝓝 (potential ((δ * A) 0 0, (δ * A) 1 0))) := by
    refine (tendsto_cuspPotential_along_chart f (δ * A) 0 hP hLimits).congr fun t => ?_
    rw [mul_smul]
    change P ((g • (A • ofComplex (verticalLine 0 t)) : ℍ) : ℂ) =
      P (cuspChart (g 0 0) (g 0 1) (g 1 0) (g 1 1) (z t))
    rw [coe_smul_of_det_pos hPos]
    rfl
  exact primitive_endpoint_shift_of_tendsto hShift hIn
    (tendsto_cuspPotential_along_chart f A 0 hP hLimits) hTrans

private theorem firstColumn_mul_S (A : SL(2, ℤ)) (i : Fin 2) :
    (A * ModularGroup.S) i 0 = A i 1 := by
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  simp [ModularGroup.S]

/-- With the same conductor-389 projective label, two determinant-one
matrices give the same oriented difference from second column to first. -/
theorem cuspPeriod_eq_of_projectiveIndex (f : CuspForm level389Group 2)
    {P : ℂ → ℂ} (hP : ∀ z ∈ upperHalfPlaneSet, HasDerivAt P (f (ofComplex z)) z)
    {potential : ℤ × ℤ → ℂ} (hLimits : VerticalCuspLimits P potential)
    {A B : SL(2, ℤ)} {i : ℕ}
    (hA : projectiveIndex (A 1 0) (A 1 1) = some i)
    (hB : projectiveIndex (B 1 0) (B 1 1) = some i) :
    potential (B 0 0, B 1 0) - potential (B 0 1, B 1 1) =
      potential (A 0 0, A 1 0) - potential (A 0 1, A 1 1) := by
  let δ := B * A⁻¹
  have hδ : δ ∈ CongruenceSubgroup.Gamma0 389 :=
    mul_inv_mem_Gamma0_of_projectiveIndex hA hB
  have hAct : δ * A = B := by simp [δ, mul_assoc]
  have hFinish := cuspPotential_shift_of_left_mul f hP hLimits hδ A
  have hStart := cuspPotential_shift_of_left_mul f hP hLimits hδ (A * ModularGroup.S)
  rw [hAct] at hFinish
  rw [← mul_assoc, hAct] at hStart
  simp only [firstColumn_mul_S] at hStart
  exact period_eq_of_endpoint_shifts hStart hFinish

/-- A potential obtained from the primitive supplies a single period value
for each computed label, including the sign normalization of reversed edges. -/
theorem exists_edgePeriods_of_cuspForm (f : CuspForm level389Group 2)
    {P : ℂ → ℂ} (hP : ∀ z ∈ upperHalfPlaneSet, HasDerivAt P (f (ofComplex z)) z)
    {potential : ℤ × ℤ → ℂ} (hLimits : VerticalCuspLimits P potential) :
    ∃ period : ℕ → ℂ, EdgePeriods potential period := by
  classical
  let period (i : ℕ) : ℂ :=
    if h : ∃ A : SL(2, ℤ), projectiveIndex (A 1 0) (A 1 1) = some i then
      potential (h.choose 0 0, h.choose 1 0) - potential (h.choose 0 1, h.choose 1 1)
    else 0
  refine ⟨period, fun u v => ?_⟩
  let s := v.1 * u.2 - u.1 * v.2
  change (s = 1 ∨ s = -1) → ∀ i, projectiveIndex (s * v.2) u.2 = some i →
    period i = potential v - potential u
  intro hs i hi
  have hsSquare : s * s = 1 := by
    rcases hs with h | h <;> rw [h] <;> decide
  have hsNonzero : s ≠ 0 := by intro h; simp [h] at hsSquare
  let B : SL(2, ℤ) := ⟨!![s * v.1, u.1; s * v.2, u.2], by
    rw [Matrix.det_fin_two_of]
    calc
      _ = s * s := by dsimp [s]; ring
      _ = 1 := hsSquare⟩
  have hB : projectiveIndex (B 1 0) (B 1 1) = some i := hi
  have hExists : ∃ A : SL(2, ℤ), projectiveIndex (A 1 0) (A 1 1) = some i := ⟨B, hB⟩
  have hv : v ≠ (0, 0) := by intro h; simp [s, h] at hsSquare
  have hv' : (s * v.1, s * v.2) ≠ (0, 0) := by
    intro h
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
    exact hv (Prod.ext ((mul_eq_zero.mp h₁).resolve_left hsNonzero)
      ((mul_eq_zero.mp h₂).resolve_left hsNonzero))
  have hSame : SameCusp (s * v.1, s * v.2) v := ⟨hv', hv, by dsimp; ring⟩
  rw [show period i = _ from dite_eq_left hExists]
  have hCompare := (cuspPeriod_eq_of_projectiveIndex f hP hLimits hExists.choose_spec hB).symm
  change potential (hExists.choose 0 0, hExists.choose 1 0) -
      potential (hExists.choose 0 1, hExists.choose 1 1) =
      potential (s * v.1, s * v.2) - potential u at hCompare
  rwa [hLimits.sameCusp hSame] at hCompare

/-- The winding certificate annihilates the central period of any
weight-two level-389 cusp form with the specified Hecke equation and a primitive. -/
theorem exists_cuspPotential_with_central_period_zero (f : CuspForm level389Group 2)
    {P : ℂ → ℂ} (hP : ∀ z ∈ upperHalfPlaneSet, HasDerivAt P (f (ofComplex z)) z)
    (hEigen : ∀ z ∈ upperHalfPlaneSet, let F := fun w : ℂ => f (ofComplex w)
      2 * F z + (2 * F (2 * z) + (F (z / 2) / 2 + F ((z + 1) / 2) / 2)) = 0) :
    ∃ potential : ℤ × ℤ → ℂ, VerticalCuspLimits P potential ∧
      potential (1, 0) = potential (0, 1) := by
  obtain ⟨potential, hLimits⟩ := exists_verticalCuspLimits_of_cuspForm f hP
  obtain ⟨period, hEdge⟩ := exists_edgePeriods_of_cuspForm f hP hLimits
  exact ⟨potential, hLimits,
    infinity_potential_eq_zero_cusp_of_vertical_limits hP hEigen hLimits hEdge⟩

#print axioms cuspPeriod_eq_of_projectiveIndex
#print axioms exists_edgePeriods_of_cuspForm
#print axioms exists_cuspPotential_with_central_period_zero

end BSD.Curve389A1
