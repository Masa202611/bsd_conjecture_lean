module

public import BSDTwoWindows
public import BSDOrderFour
import Mathlib.Tactic.FieldSimp

/-! A double crossing in the q coordinate gives a fourth-order upper bound. -/

@[expose] public section
namespace BSD

open Asymptotics Filter Set

theorem TwoWindows.mellin_order {Q w : ℝ → ℝ} {a b d e R N B c : ℝ}
    (h : TwoWindows Q a b d e R)
    (hN : 0 < N) (hB : 0 < B) (hc : 0 < c) (fix : 1/(N*c) = c)
    (hlo : e < Real.exp (-(B*c))) (hhi : Real.exp (-(B*c)) ≤ R)
    (hCont : ContinuousOn w (Ioi 0))
    (hFr : ∀ t : ℝ, 0 < t → w (1/(N*t)) = (N*t^2) * w t)
    (hSeries : ∀ t ∈ Ici c, w t = Real.exp (-(B*t)) * Q (Real.exp (-(B*t)))) :
    analyticOrderAt (mellin (fun t => (w t : ℂ))) 1 ≤ 4 := by
  let q := fun t : ℝ => Real.exp (-(B*t))
  have pos (t : ℝ) : 0 < q t := Real.exp_pos _
  have anti : StrictAnti q := fun _ _ hst =>
    Real.exp_lt_exp.mpr (neg_lt_neg (mul_lt_mul_of_pos_left hst hB))
  have rangeQ (t : ℝ) (ht : c ≤ t) : q t ∈ Icc 0 R :=
    ⟨(pos t).le, (anti.antitone ht).trans hhi⟩
  have htop : ∀ r : ℝ, (fun t => (w t : ℂ)) =O[atTop] (fun t => t ^ (-r)) := by
    obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn h.cont
    have hh : (fun t => (w t : ℂ)) =O[atTop] q := by
      refine IsBigO.of_bound C ?_
      filter_upwards [eventually_ge_atTop c] with t ht
      have hw : w t = q t * Q (q t) := hSeries t ht
      rw [hw, Complex.norm_real, norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (hC _ (rangeQ t ht)) (norm_nonneg _)
    intro r
    rw [show q = fun t => Real.exp (-B*t) by funext t; simp [q]] at hh
    exact hh.trans (isLittleO_exp_neg_mul_rpow_atTop hB (-r)).isBigO
  obtain ⟨u, hu, v, hv, _, _, early, middle, late⟩ := h.crossings
  let T := fun z : ℝ => -Real.log z / B
  have ht (z : ℝ) (hz : 0 < z) : q (T z) = z := by
    have he : -(B * T z) = Real.log z := by unfold T; field_simp
    exact (congrArg Real.exp he).trans (Real.exp_log hz)
  have huv := hu.2.trans (h.gap.trans hv.1)
  have hqu := ht u (h.left.trans hu.1)
  have hqv := ht v ((h.left.trans hu.1).trans huv)
  have hcv : c < T v := lt_of_not_ge fun hh =>
    (show q (T v) < q c from hqv.trans_lt (hv.2.trans hlo)).not_ge (anti.antitone hh)
  have hvu : T v < T u := lt_of_not_ge fun hh =>
    (hqu.trans_lt (huv.trans_eq hqv.symm)).not_ge (anti.antitone hh)
  refine mellin_order_le_four_of_two_cuts hN hc fix hcv hvu hCont htop hFr ?_ ?_ ?_
  · intro t htc
    rw [hSeries t htc.1]
    exact mul_pos (pos t) (late _ ⟨hqv.symm.trans_lt (anti htc.2), (rangeQ t htc.1).2⟩)
  · intro t htc
    rw [hSeries t (hcv.trans htc.1).le]
    exact mul_neg_of_pos_of_neg (pos t)
      (middle _ ⟨hqu.symm.trans_lt (anti htc.2), (anti htc.1).trans_eq hqv⟩)
  · intro t htc
    rw [hSeries t ((hcv.trans hvu).trans htc).le]
    exact mul_pos (pos t) (early _ ⟨(pos t).le,(anti htc).trans_eq hqu⟩)

#print axioms TwoWindows.mellin_order

end BSD
