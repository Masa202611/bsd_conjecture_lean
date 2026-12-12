module

public import Curve389A1Parity
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! A nonzero value at the Fricke fixed point determines the sign. -/

@[expose] public section
namespace BSD.Curve389A1

open UpperHalfPlane ModularGroup Complex Set

noncomputable def axisValue (f : CuspForm level389Group 2) (t : ℝ) : ℂ :=
  f (ofComplex (I * t))

noncomputable def fixedHeight : ℝ := 1 / Real.sqrt 389

theorem fixedHeight_pos : 0 < fixedHeight :=
  one_div_pos.mpr (Real.sqrt_pos.mpr (by norm_num))

theorem fixedHeight_inv : 1 / (389 * fixedHeight) = fixedHeight := by
  apply (div_eq_iff (mul_pos (by norm_num) fixedHeight_pos).ne').2
  unfold fixedHeight
  field_simp
  nlinarith [Real.sq_sqrt (show 0 ≤ (389 : ℝ) by norm_num)]

variable {f : CuspForm level389Group 2}

theorem linked_inversion (hf : LinkedForm f) {t : ℝ} (ht : 0 < t) :
    axisValue f (1 / (389*t)) =
      (qExpansion 1 f).coeff 389 * ((389 : ℂ)*(t : ℂ)^2) * axisValue f t := by
  let _ : Fact (Nat.Prime 389) := ⟨prime389⟩
  have hw : (1 : ℝ) ∈ (gammaLevel 389).strictPeriods := by
    rw [← CongruenceSubgroup.strictWidthInfty_Gamma0 389]
    exact (gammaLevel 389).strictWidthInfty_mem_strictPeriods
  have h := primeFricke_eigen (p := 389) f ((qExpansion 1 f).coeff 389) (by
    intro n
    by_cases hn : n = 0
    · rw [hn, mul_zero, CuspFormClass.qExpansion_coeff_zero f one_pos hw, mul_zero]
    exact hf.2.1 n hn) (ofComplex (I * t))
  have h1 : 0 < (I * (t : ℂ)).im := by simpa
  have h2 : 0 < (I * (↑(1 / (389*t)) : ℂ)).im := by
    simpa using one_div_pos.mpr (mul_pos (by norm_num : (0 : ℝ) < 389) ht)
  have he : S • dilate 389 (ofComplex (I * t)) = ofComplex (I * (↑(1 / (389*t)) : ℂ)) := by
    apply UpperHalfPlane.ext
    rw [modular_S_smul]
    simp only [dilate, ofComplex_apply_of_im_pos h1, ofComplex_apply_of_im_pos h2]
    push_cast
    rw [inv_neg, mul_inv_rev, mul_inv_rev, inv_I]
    ring
  rw [primeFricke_apply, he, div_eq_iff (mul_ne_zero (by norm_num)
    (pow_ne_zero _ (UpperHalfPlane.ne_zero _)))] at h
  unfold axisValue
  rw [h, ofComplex_apply_of_im_pos h1]
  simp only [mul_pow, I_sq, Nat.cast_ofNat]
  ring

/-- A real q-series description is required only above the fixed height. -/
structure AxisCertificate (f : CuspForm level389Group 2) (Q : ℝ → ℝ) : Prop where
  series : ∀ t ∈ Ici fixedHeight, axisValue f t =
    ((Real.exp (-(2 * Real.pi * t)) * Q (Real.exp (-(2 * Real.pi * t))) : ℝ) : ℂ)
  cont : ContinuousOn Q (Icc 0 (3 / 4))
  decreasing : ∀ q ∈ Ioo 0 (3 / 4), deriv Q q < 0
  initial : 0 < Q 0
  negative : Q (2 / 5) < 0

theorem fixed_nonzero {Q : ℝ → ℝ} (hq : AxisCertificate f Q) :
    axisValue f fixedHeight ≠ 0 := by
  let x := Real.exp (-(2 * Real.pi * fixedHeight))
  have hx : (1 / 2 : ℝ) < x ∧ x < (3 / 4 : ℝ) := by
    dsimp [x, fixedHeight]
    rw [mul_one_div]
    exact fixedPoint_q_bounds
  have ha : StrictAntiOn Q (Icc 0 (3 / 4)) :=
    strictAntiOn_of_deriv_neg (convex_Icc _ _) hq.cont fun q h =>
      hq.decreasing q (by simpa only [interior_Icc] using h)
  have hn : Q x < 0 :=
    (ha (show (2 / 5 : ℝ) ∈ Icc 0 (3 / 4) by norm_num)
      ⟨(lt_trans (by norm_num) hx.1).le, hx.2.le⟩ (lt_trans (by norm_num) hx.1)).trans hq.negative
  rw [hq.series fixedHeight le_rfl]
  exact ofReal_ne_zero.mpr (mul_ne_zero (Real.exp_pos _).ne' hn.ne)

theorem sign_of_fixed_nonzero (hf : LinkedForm f) (hn : axisValue f fixedHeight ≠ 0) :
    (qExpansion 1 f).coeff 389 = 1 := by
  have h := linked_inversion hf fixedHeight_pos
  have he : (389 : ℂ) * (fixedHeight : ℂ)^2 = 1 := by
    have hu := (div_eq_iff (mul_pos (by norm_num) fixedHeight_pos).ne').mp fixedHeight_inv
    exact_mod_cast (show (389 : ℝ) * fixedHeight^2 = 1 by nlinarith)
  rw [fixedHeight_inv, he, mul_one] at h
  exact mul_right_cancel₀ hn (h.symm.trans (one_mul _).symm)

#print axioms fixedHeight_pos
#print axioms fixedHeight_inv
#print axioms linked_inversion
#print axioms fixed_nonzero
#print axioms sign_of_fixed_nonzero

end BSD.Curve389A1
