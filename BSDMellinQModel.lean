module

public import BSDMellinSignChanges
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# From a decreasing q-series quotient to an analytic-order bound

On the upper half of the positive axis, `q = exp (-B*t)` reverses the order.
If `f(q)/q` decreases across zero, the kernel changes from negative to
positive. Fricke reflection and the quadratic moment test then bound the
central analytic order.
-/

@[expose] public section

namespace BSD

open Asymptotics Filter Set

theorem analyticOrderAt_mellin_one_le_two_of_decreasing_q_model
    {w Q : ℝ → ℝ} {N B c : ℝ} (hN : 0 < N) (hB : 0 < B) (hc : 0 < c)
    (hFixed : 1 / (N * c) = c) (hCont : ContinuousOn w (Ioi 0))
    (hFricke : ∀ t : ℝ, 0 < t → w (1 / (N * t)) = (N * t ^ 2) * w t)
    (hSeries : ∀ t ∈ Ici c, w t = Real.exp (-(B * t)) * Q (Real.exp (-(B * t))))
    (hQCont : ContinuousOn Q (Icc 0 (Real.exp (-(B * c)))))
    (hQAnti : StrictAntiOn Q (Icc 0 (Real.exp (-(B * c)))))
    (hQ₀ : 0 < Q 0) (hQc : Q (Real.exp (-(B * c))) < 0) :
    analyticOrderAt (mellin (fun t => (w t : ℂ))) 1 ≤ 2 := by
  let q : ℝ → ℝ := fun t => Real.exp (-(B * t))
  have hqPos (t : ℝ) : 0 < q t := Real.exp_pos _
  have hqAnti : StrictAnti q := fun _ _ hst =>
    Real.exp_lt_exp.mpr (neg_lt_neg (mul_lt_mul_of_pos_left hst hB))
  have hqMem {t : ℝ} (ht : c ≤ t) : q t ∈ Icc 0 (q c) :=
    ⟨(hqPos t).le, hqAnti.antitone ht⟩
  have hTop : ∀ r : ℝ, (fun t => (w t : ℂ)) =O[atTop] (fun t => t ^ (-r)) := by
    have hExp : (fun t => (w t : ℂ)) =O[atTop] q := by
      refine IsBigO.of_bound (max |Q (q c)| |Q 0|) ?_
      filter_upwards [eventually_ge_atTop c] with t ht
      have hUpper := hQAnti.antitoneOn (left_mem_Icc.mpr (hqPos c).le) (hqMem ht) (hqPos t).le
      have hLower := hQAnti.antitoneOn (hqMem ht) (right_mem_Icc.mpr (hqPos c).le)
        (hqAnti.antitone ht)
      have hAbs : |Q (q t)| ≤ max |Q (q c)| |Q 0| := abs_le.mpr
        ⟨(neg_le_neg (le_max_left _ _)).trans ((neg_abs_le _).trans hLower),
          hUpper.trans ((le_abs_self _).trans (le_max_right _ _))⟩
      have hEq : w t = q t * Q (q t) := hSeries t ht
      rw [hEq, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
        abs_of_pos (hqPos t), mul_comm]
      exact mul_le_mul_of_nonneg_right hAbs (hqPos t).le
    intro r
    have hq : q = (fun t => Real.exp (-B * t)) := by
      funext t
      dsimp [q]
      rw [neg_mul]
    rw [hq] at hExp
    exact hExp.trans (isLittleO_exp_neg_mul_rpow_atTop hB (-r)).isBigO
  obtain ⟨v, hv, hZero⟩ := intermediate_value_Icc' (hqPos c).le hQCont
    (show (0 : ℝ) ∈ Icc (Q (q c)) (Q 0) from ⟨hQc.le, hQ₀.le⟩)
  have hv₀ : 0 < v := lt_of_le_of_ne hv.1 (by
    intro h
    rw [← h] at hZero
    exact hQ₀.ne' hZero)
  have hvc : v < q c := lt_of_le_of_ne hv.2 (by
    intro h
    rw [h] at hZero
    exact hQc.ne hZero)
  let b := -Real.log v / B
  have hqb : q b = v := by
    have hArg : -(B * b) = Real.log v := by
      dsimp [b]
      field_simp [hB.ne']
    exact (congrArg Real.exp hArg).trans (Real.exp_log hv₀)
  have hcb : c < b := by
    by_contra! hbc
    have h := hqAnti.antitone hbc
    rw [hqb] at h
    exact hvc.not_ge h
  refine analyticOrderAt_mellin_one_le_two_of_fricke hN hc hcb hFixed hCont
    hTop hFricke ?_ ?_ ?_
  · intro t ht
    have hq := hqAnti.antitone ht.2
    rw [hqb] at hq
    have hQ := hQAnti.antitoneOn hv (hqMem ht.1) hq
    rw [hZero] at hQ
    exact (hSeries t ht.1).trans_le (mul_nonpos_of_nonneg_of_nonpos (hqPos t).le hQ)
  · intro t ht
    have hq := hqAnti.antitone ht
    rw [hqb] at hq
    have hQ := hQAnti.antitoneOn (hqMem (hcb.le.trans ht)) hv hq
    rw [hZero] at hQ
    exact (hSeries t (hcb.le.trans ht)).symm ▸ mul_nonneg (hqPos t).le hQ
  · let t := b + 1
    have hbt : b < t := by dsimp [t]; linarith
    have hct : c ≤ t := (hcb.trans hbt).le
    have hq := hqAnti hbt
    rw [hqb] at hq
    have hQ := hQAnti (hqMem hct) hv hq
    rw [hZero] at hQ
    exact ⟨t, hbt, (hSeries t hct).symm ▸ mul_pos (hqPos t) hQ⟩

#print axioms analyticOrderAt_mellin_one_le_two_of_decreasing_q_model

end BSD
