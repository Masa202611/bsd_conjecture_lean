module

public import Curve389A1HeckePrimitive
public import Curve389A1ManinPeriods
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Vertical limits of a primitive give the endpoint potentials used in
the winding certificate. Positive affine maps carry vertical lines to
vertical lines, including those above distinct real parts at infinity. -/

@[expose] public section

namespace BSD.Curve389A1

open Complex Filter Set UpperHalfPlane
open scoped Topology

noncomputable def verticalLine (x y : ℝ) : ℂ := x + (y : ℂ) * Complex.I

/-- At a finite cusp, take the vertical limit from above. At infinity, every
fixed real part must give the same limit as the imaginary part tends to infinity. -/
structure VerticalCuspLimits (P : ℂ → ℂ) (potential : ℤ × ℤ → ℂ) : Prop where
  atRational : ∀ u : ℤ × ℤ, u.2 ≠ 0 →
    Tendsto (fun t : ℝ => P (verticalLine ((u.1 : ℝ) / u.2) t⁻¹))
      atTop (𝓝 (potential u))
  atInfinity : ∀ u : ℤ × ℤ, u.2 = 0 → u.1 ≠ 0 → ∀ x : ℝ,
    Tendsto (fun t : ℝ => P (verticalLine x t)) atTop (𝓝 (potential u))

theorem VerticalCuspLimits.sameCusp {P : ℂ → ℂ} {potential : ℤ × ℤ → ℂ}
    (hLimits : VerticalCuspLimits P potential) {u v : ℤ × ℤ} (h : SameCusp u v) :
    potential u = potential v := by
  rcases u with ⟨a, c⟩
  rcases v with ⟨b, d⟩
  obtain ⟨ha₀, hb₀, hab⟩ := h
  change a * d = c * b at hab
  by_cases hc : c = 0
  · have ha : a ≠ 0 := by simpa [hc] using ha₀
    have hd : d = 0 := (mul_eq_zero.mp (by simpa [hc] using hab)).resolve_left ha
    have hb : b ≠ 0 := by simpa [hd] using hb₀
    exact tendsto_nhds_unique (hLimits.atInfinity (a, c) hc ha 0)
      (hLimits.atInfinity (b, d) hd hb 0)
  · have hd : d ≠ 0 := by
      intro hd
      have hb : b = 0 := (mul_eq_zero.mp (by simpa [hd] using hab.symm)).resolve_left hc
      exact hb₀ (by simp [hb, hd])
    have hEq : (a : ℝ) / c = (b : ℝ) / d := by
      apply (div_eq_div_iff (by exact_mod_cast hc) (by exact_mod_cast hd)).2
      exact_mod_cast hab.trans (mul_comm c b)
    exact tendsto_nhds_unique (hLimits.atRational (a, c) hc)
      (by simpa only [hEq] using hLimits.atRational (b, d) hd)

private theorem affine_verticalLine (k b x y : ℝ) :
    (k : ℂ) * verticalLine x y + (b : ℂ) = verticalLine (k * x + b) (k * y) := by
  simp only [verticalLine, ofReal_add, ofReal_mul]
  ring

private theorem verticalLine_mem {x y : ℝ} (hy : 0 < y) :
    verticalLine x y ∈ upperHalfPlaneSet := by
  change 0 < (verticalLine x y).im
  simpa [verticalLine, add_im, mul_im] using hy

private theorem tendsto_affine_finite {P : ℂ → ℂ} {k b x : ℝ} {v : ℂ}
    (hk : 0 < k)
    (h : Tendsto (fun t : ℝ => P (verticalLine (k * x + b) t⁻¹)) atTop (𝓝 v)) :
    Tendsto (fun t : ℝ => P ((k : ℂ) * verticalLine x t⁻¹ + (b : ℂ))) atTop (𝓝 v) := by
  have ht : Tendsto (fun t : ℝ => t / k) atTop atTop :=
    (tendsto_div_const_atTop_of_pos hk).2 tendsto_id
  refine (h.comp ht).congr' (Eventually.of_forall fun t => ?_)
  change P (verticalLine (k * x + b) (t / k)⁻¹) =
    P ((k : ℂ) * verticalLine x t⁻¹ + (b : ℂ))
  rw [inv_div, div_eq_mul_inv, affine_verticalLine]

private theorem tendsto_affine_infinity {P : ℂ → ℂ} {k b : ℝ} {v : ℂ}
    (hk : 0 < k)
    (h : Tendsto (fun t : ℝ => P (verticalLine b t)) atTop (𝓝 v)) :
    Tendsto (fun t : ℝ => P ((k : ℂ) * verticalLine 0 t + (b : ℂ))) atTop (𝓝 v) := by
  have ht : Tendsto (fun t : ℝ => k * t) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos hk).2 tendsto_id
  simpa only [Function.comp_def, affine_verticalLine, mul_zero, zero_add] using h.comp ht

private theorem two_mul_verticalLine (x y : ℝ) :
    2 * verticalLine x y = (↑(2 : ℝ) : ℂ) * verticalLine x y + ↑(0 : ℝ) := by simp

private theorem half_verticalLine (x y : ℝ) :
    verticalLine x y / 2 = (↑(1 / 2 : ℝ) : ℂ) * verticalLine x y + ↑(0 : ℝ) := by
  push_cast
  ring

private theorem shifted_half_verticalLine (x y : ℝ) :
    (verticalLine x y + 1) / 2 =
      (↑(1 / 2 : ℝ) : ℂ) * verticalLine x y + ↑(1 / 2 : ℝ) := by
  push_cast
  ring

/-- The same Hecke sum occurs at each cusp. The three affine maps act on
homogeneous coordinates as `(2a,c)`, `(a,2c)`, and `(a+c,2c)`. -/
theorem hecke_cusp_sum_eq_const {P : ℂ → ℂ} {potential : ℤ × ℤ → ℂ}
    (hLimits : VerticalCuspLimits P potential)
    (hConst : EqOn (heckePrimitive P) (fun _ => heckePrimitive P Complex.I) upperHalfPlaneSet)
    {a c : ℤ} (hNonzero : (a, c) ≠ (0, 0)) :
    2 * potential (a, c) +
      (potential (2 * a, c) + (potential (a, 2 * c) + potential (a + c, 2 * c))) =
      heckePrimitive P Complex.I := by
  have hTwo : (0 : ℝ) < 2 := by norm_num
  have hHalf : (0 : ℝ) < 1 / 2 := by norm_num
  by_cases hc : c = 0
  · subst c
    have ha : a ≠ 0 := by simpa using hNonzero
    have ht : ∀ᶠ t : ℝ in atTop, verticalLine 0 t ∈ upperHalfPlaneSet :=
      (eventually_gt_atTop 0).mono fun _ h => verticalLine_mem h
    apply heckePrimitive_limit_value hConst ht (hLimits.atInfinity (a, 0) rfl ha 0)
    · simpa only [two_mul_verticalLine] using tendsto_affine_infinity hTwo
        (hLimits.atInfinity (2 * a, 0) rfl (mul_ne_zero (by decide) ha) 0)
    · simpa only [half_verticalLine, mul_zero] using tendsto_affine_infinity hHalf
        (hLimits.atInfinity (a, 0) rfl ha 0)
    · simpa only [shifted_half_verticalLine, add_zero, mul_zero] using
        tendsto_affine_infinity hHalf
        (hLimits.atInfinity (a, 0) rfl ha (1 / 2))
  · let x : ℝ := (a : ℝ) / c
    have hc₂ : 2 * c ≠ 0 := mul_ne_zero (by decide) hc
    have hcR : (c : ℝ) ≠ 0 := by exact_mod_cast hc
    have hDoubled : ((2 * a : ℤ) : ℝ) / c = 2 * x + 0 := by
      push_cast
      simp [x, mul_div_assoc]
    have hHalved : (a : ℝ) / ((2 * c : ℤ) : ℝ) = 1 / 2 * x + 0 := by
      push_cast
      dsimp [x]
      rw [add_zero]
      field_simp
    have hShifted : ((a + c : ℤ) : ℝ) / ((2 * c : ℤ) : ℝ) = 1 / 2 * x + 1 / 2 := by
      push_cast
      dsimp [x]
      field_simp
    have ht : ∀ᶠ t : ℝ in atTop, verticalLine x t⁻¹ ∈ upperHalfPlaneSet :=
      (eventually_gt_atTop 0).mono fun _ h => verticalLine_mem (inv_pos.mpr h)
    apply heckePrimitive_limit_value hConst ht (hLimits.atRational (a, c) hc)
    · simpa only [two_mul_verticalLine] using tendsto_affine_finite (x := x) hTwo
        (by simpa only [hDoubled] using hLimits.atRational (2 * a, c) hc)
    · simpa only [half_verticalLine] using tendsto_affine_finite (x := x) hHalf
        (by simpa only [hHalved] using hLimits.atRational (a, 2 * c) hc₂)
    · simpa only [shifted_half_verticalLine] using tendsto_affine_finite (x := x) hHalf
        (by simpa only [hShifted] using hLimits.atRational (a + c, 2 * c) hc₂)

/-- Subtracting the endpoint sums annihilates each computed Hecke row. -/
theorem heckePeriodValue_eq_zero_of_vertical_limits {P : ℂ → ℂ}
    {potential : ℤ × ℤ → ℂ} {period : ℕ → ℂ}
    (hLimits : VerticalCuspLimits P potential)
    (hConst : EqOn (heckePrimitive P) (fun _ => heckePrimitive P Complex.I) upperHalfPlaneSet)
    (hEdge : EdgePeriods potential period) {i : ℕ} (hi : i < 390) :
    heckePeriodValue potential period i = 0 := by
  by_cases h : i = 389
  · subst i
    have he := hEdge (0, 1) (1, 0) (Or.inl (by decide)) 389 (by decide)
    have hu := hecke_cusp_sum_eq_const hLimits hConst (a := 0) (c := 1) (by decide)
    have hv := hecke_cusp_sum_eq_const hLimits hConst (a := 1) (c := 0) (by decide)
    norm_num [heckePeriodValue, he] at ⊢
    norm_num at hu hv
    linear_combination hv - hu
  · have hLt : (i : ℤ) < 389 := by omega
    have hMod := Int.emod_eq_of_lt (show 0 ≤ (i : ℤ) by omega) hLt
    have hPow : powMod389 1 9 387 = 1 := by decide
    have hIndex : projectiveIndex 1 (i : ℤ) = some i := by
      simp [projectiveIndex, hPow, hMod]
    have he := hEdge (-1, i) (0, 1) (Or.inl (by simp)) i (by simpa using hIndex)
    simp only [heckePeriodValue, ite_eq_right h, he]
    linear_combination hecke_cusp_sum_eq_const hLimits hConst
        (a := 0) (c := 1) (by decide) -
      hecke_cusp_sum_eq_const hLimits hConst (a := -1) (c := i) (by simp)

/-- The winding certificate gives equal endpoint potentials for a primitive
of a Hecke eigenfunction with eigenvalue `-2` and compatible cusp limits. -/
theorem infinity_potential_eq_zero_cusp_of_vertical_limits {f P : ℂ → ℂ}
    {potential : ℤ × ℤ → ℂ} {period : ℕ → ℂ}
    (hPrimitive : ∀ z ∈ upperHalfPlaneSet, HasDerivAt P (f z) z)
    (hEigen : ∀ z ∈ upperHalfPlaneSet,
      2 * f z + (2 * f (2 * z) + (f (z / 2) / 2 + f ((z + 1) / 2) / 2)) = 0)
    (hLimits : VerticalCuspLimits P potential)
    (hEdge : EdgePeriods potential period) :
    potential (1, 0) = potential (0, 1) := by
  have hCusp : ∀ u v, SameCusp u v → potential u = potential v :=
    fun _ _ h => hLimits.sameCusp h
  exact infinity_potential_eq_zero_cusp_of_hecke_periods hCusp hEdge
    (fun _ hi _ _ h => evaluate_maninRow_eq_zero hCusp hEdge hi h)
    (fun _ hi => heckePeriodValue_eq_zero_of_vertical_limits hLimits
      (heckePrimitive_eqOn_const hPrimitive hEigen) hEdge hi)

#print axioms VerticalCuspLimits.sameCusp
#print axioms hecke_cusp_sum_eq_const
#print axioms heckePeriodValue_eq_zero_of_vertical_limits
#print axioms infinity_potential_eq_zero_cusp_of_vertical_limits

end BSD.Curve389A1
