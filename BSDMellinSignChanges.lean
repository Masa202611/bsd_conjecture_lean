module

public import BSDMellinMoments
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# An analytic-order bound from two sign changes

Two breakpoints on the positive axis give a quadratic in the logarithmic
coordinate. The quadratic and the kernel have the same weak sign away from
the breakpoints. Strict positivity at one exterior point makes the resulting
integral strictly positive.
-/

@[expose] public section

namespace BSD

open Asymptotics Filter MeasureTheory Set
open scoped Topology

theorem analyticOrderAt_mellin_one_le_two_of_sign_changes {w : ℝ → ℝ} {a b : ℝ}
    (ha : 0 < a) (hab : a < b)
    (hCont : ContinuousOn w (Ioi 0))
    (hTop : ∀ r : ℝ, (fun t => (w t : ℂ)) =O[atTop] (fun t => t ^ (-r)))
    (hBot : ∀ r : ℝ, (fun t => (w t : ℂ)) =O[𝓝[>] 0] (fun t => t ^ (-r)))
    (hLeft : ∀ t ∈ Ioc 0 a, 0 ≤ w t)
    (hMiddle : ∀ t ∈ Icc a b, w t ≤ 0)
    (hRight : ∀ t ∈ Ici b, 0 ≤ w t)
    (hPos : ∃ t ∈ Ioi b, 0 < w t) :
    analyticOrderAt (mellin (fun t => (w t : ℂ))) 1 ≤ 2 := by
  let coeff : ℕ → ℝ := fun
    | 0 => Real.log a * Real.log b
    | 1 => -(Real.log a + Real.log b)
    | _ => 1
  have hPoly (t : ℝ) :
      (∑ j ∈ Finset.range (2 + 1), coeff j * (Real.log t ^ j * w t)) =
        (Real.log t - Real.log a) * (Real.log t - Real.log b) * w t := by
    norm_num [Finset.sum_range_succ, coeff]
    ring
  have hLoc := (Complex.continuous_ofReal.comp_continuousOn hCont).locallyIntegrableOn
    measurableSet_Ioi (μ := volume)
  refine (show analyticOrderAt (mellin (fun t => (w t : ℂ))) 1 ≤ (↑(2 : ℕ) : ℕ∞) from
    analyticOrderAt_mellin_one_le_of_polynomial_test (m := 2) coeff hLoc hTop hBot ?_ ?_)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht₀ : 0 < t := ht
    rw [hPoly t]
    by_cases hta : t ≤ a
    · exact mul_nonneg
        (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (Real.log_le_log ht₀ hta))
          (sub_nonpos.mpr (Real.log_le_log ht₀ (hta.trans hab.le))))
        (hLeft t ⟨ht₀, hta⟩)
    by_cases htb : t ≤ b
    · have hat : a ≤ t := le_of_not_ge hta
      exact mul_nonneg_of_nonpos_of_nonpos
        (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (Real.log_le_log ha hat))
          (sub_nonpos.mpr (Real.log_le_log ht₀ htb))) (hMiddle t ⟨hat, htb⟩)
    have hbt : b ≤ t := le_of_not_ge htb
    exact mul_nonneg
      (mul_nonneg (sub_nonneg.mpr (Real.log_le_log ha (hab.le.trans hbt)))
        (sub_nonneg.mpr (Real.log_le_log (ha.trans hab) hbt))) (hRight t hbt)
  · obtain ⟨t₀, ht₀, hw₀⟩ := hPos
    have hbt₀ : b < t₀ := ht₀
    have hp₀ : 0 < t₀ := (ha.trans hab).trans hbt₀
    have hNearW : {t : ℝ | 0 < w t} ∈ 𝓝 t₀ :=
      (hCont.continuousAt (Ioi_mem_nhds hp₀)) (Ioi_mem_nhds hw₀)
    rw [Measure.restrict_apply' measurableSet_Ioi]
    refine Measure.measure_pos_of_mem_nhds volume
      (mem_of_superset (inter_mem (Ioi_mem_nhds hbt₀) hNearW) ?_)
    rintro t ⟨ht, hw⟩
    have hbt : b < t := ht
    have hA := sub_pos.mpr (Real.log_lt_log ha (hab.trans hbt))
    have hB := sub_pos.mpr (Real.log_lt_log (ha.trans hab) hbt)
    refine ⟨?_, (ha.trans hab).trans hbt⟩
    change (∑ j ∈ Finset.range (2 + 1), coeff j * (Real.log t ^ j * w t)) ≠ 0
    rw [hPoly t]
    exact (mul_pos (mul_pos hA hB) hw).ne'

/-- A weight-two Fricke equation transfers rapid decay at infinity to the
other end of the positive axis. -/
theorem isBigO_nhdsGT_zero_of_fricke {w : ℝ → ℝ} {N : ℝ} (hN : 0 < N)
    (hTop : ∀ r : ℝ, (fun t => (w t : ℂ)) =O[atTop] (fun t => t ^ (-r)))
    (hFricke : ∀ t : ℝ, 0 < t → w (1 / (N * t)) = (N * t ^ 2) * w t) (r : ℝ) :
    (fun t => (w t : ℂ)) =O[𝓝[>] 0] (fun t => t ^ (-r)) := by
  have hT : Tendsto (fun t : ℝ => 1 / (N * t)) (𝓝[>] 0) atTop := by
    simpa only [one_div, mul_inv_rev, mul_comm] using
      tendsto_inv_nhdsGT_zero.const_mul_atTop (inv_pos.mpr hN)
  obtain ⟨C, hBound⟩ := isBigO_iff.mp (hTop (2 - r))
  refine IsBigO.of_bound (C * N ^ (2 - r) / N) ?_
  have hEventually : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Ioi 0 := eventually_mem_nhdsWithin
  filter_upwards [hEventually, hT.eventually hBound] with t ht h
  have ht₀ : 0 < t := ht
  have hNt : 0 < N * t := mul_pos hN ht₀
  have hScale : 0 < N * t ^ 2 := mul_pos hN (pow_pos ht₀ 2)
  have hNorm : ‖(w (1 / (N * t)) : ℂ)‖ = (N * t ^ 2) * ‖(w t : ℂ)‖ := by
    rw [hFricke t ht₀, Complex.ofReal_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hScale]
  have hPower : (1 / (N * t)) ^ (-(2 - r)) = N ^ (2 - r) * t ^ (2 - r) := by
    rw [one_div, Real.inv_rpow hNt.le, ← Real.rpow_neg hNt.le, neg_neg,
      Real.mul_rpow hN.le ht₀.le]
  have hShift : t ^ (2 - r) = t ^ (2 : ℕ) * t ^ (-r) := by
    rw [sub_eq_add_neg, Real.rpow_add ht₀, Real.rpow_two]
  change ‖(w (1 / (N * t)) : ℂ)‖ ≤ C * ‖(1 / (N * t)) ^ (-(2 - r))‖ at h
  rw [hNorm, hPower, Real.norm_eq_abs,
    abs_of_pos (mul_pos (Real.rpow_pos_of_pos hN _) (Real.rpow_pos_of_pos ht₀ _))] at h
  rw [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos ht₀ _)]
  refine le_of_mul_le_mul_left ?_ hScale
  calc
    _ ≤ C * (N ^ (2 - r) * t ^ (2 - r)) := h
    _ = _ := by rw [hShift]; field_simp [hN.ne']

/-- A positive Fricke factor reflects a single sign change on the upper half
of the positive axis into the two sign changes needed for the bound. -/
theorem analyticOrderAt_mellin_one_le_two_of_fricke {w : ℝ → ℝ} {N c b : ℝ}
    (hN : 0 < N) (hc : 0 < c) (hcb : c < b) (hFixed : 1 / (N * c) = c)
    (hCont : ContinuousOn w (Ioi 0))
    (hTop : ∀ r : ℝ, (fun t => (w t : ℂ)) =O[atTop] (fun t => t ^ (-r)))
    (hFricke : ∀ t : ℝ, 0 < t → w (1 / (N * t)) = (N * t ^ 2) * w t)
    (hMiddle : ∀ t ∈ Icc c b, w t ≤ 0)
    (hRight : ∀ t ∈ Ici b, 0 ≤ w t)
    (hPos : ∃ t ∈ Ioi b, 0 < w t) :
    analyticOrderAt (mellin (fun t => (w t : ℂ))) 1 ≤ 2 := by
  let invFricke : ℝ → ℝ := fun t => 1 / (N * t)
  have hInvPos {t : ℝ} (ht : 0 < t) : 0 < invFricke t :=
    one_div_pos.mpr (mul_pos hN ht)
  have hInvAnti {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) : invFricke t ≤ invFricke s :=
    one_div_le_one_div_of_le (mul_pos hN hs) (mul_le_mul_of_nonneg_left hst hN.le)
  have hInvInv {t : ℝ} (ht : 0 < t) : invFricke (invFricke t) = t := by
    dsimp [invFricke]
    field_simp [hN.ne', ht.ne']
  have hb : 0 < b := hc.trans hcb
  have hInvFix : invFricke c = c := hFixed
  have hab : invFricke b < b := ((hInvAnti hc hcb.le).trans_eq hInvFix).trans_lt hcb
  refine analyticOrderAt_mellin_one_le_two_of_sign_changes (hInvPos hb) hab hCont hTop
    (isBigO_nhdsGT_zero_of_fricke hN hTop hFricke) ?_ ?_ hRight hPos
  · intro t ht
    have hbt : b ≤ invFricke t := (hInvInv hb).symm.le.trans (hInvAnti ht.1 ht.2)
    have hwt := hRight (invFricke t) hbt
    change 0 ≤ w (1 / (N * t)) at hwt
    rw [hFricke t ht.1] at hwt
    exact (mul_nonneg_iff_of_pos_left (mul_pos hN (pow_pos ht.1 2))).mp hwt
  · intro t ht
    by_cases hct : c ≤ t
    · exact hMiddle t ⟨hct, ht.2⟩
    have ht₀ : 0 < t := (hInvPos hb).trans_le ht.1
    have hct' : c ≤ invFricke t := hInvFix.symm.le.trans (hInvAnti ht₀ (le_of_not_ge hct))
    have htb' : invFricke t ≤ b := (hInvAnti (hInvPos hb) ht.1).trans_eq (hInvInv hb)
    have hwt := hMiddle (invFricke t) ⟨hct', htb'⟩
    change w (1 / (N * t)) ≤ 0 at hwt
    rw [hFricke t ht₀] at hwt
    exact nonpos_of_mul_nonpos_right hwt (mul_pos hN (pow_pos ht₀ 2))

#print axioms analyticOrderAt_mellin_one_le_two_of_sign_changes
#print axioms isBigO_nhdsGT_zero_of_fricke
#print axioms analyticOrderAt_mellin_one_le_two_of_fricke

end BSD
