module

public import BSDMellinMoments
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Topology.Algebra.Polynomial

/-! A finite set of sign cuts gives a polynomial test in the log coordinate. -/

@[expose] public section

namespace BSD

open Asymptotics Filter MeasureTheory Set Polynomial
open scoped Topology

/-- The kernel can be nonzero in any chamber, including a bounded one. -/
theorem analyticOrderAt_mellin_one_le_of_finite_signs {w : ℝ → ℝ}
    (s : Finset ℝ) (hs : ∀ a ∈ s, 0 < a)
    (hCont : ContinuousOn w (Ioi 0))
    (hTop : ∀ r : ℝ, (fun t => (w t : ℂ)) =O[atTop] (fun t => t ^ (-r)))
    (hBot : ∀ r : ℝ, (fun t => (w t : ℂ)) =O[𝓝[>] 0] (fun t => t ^ (-r)))
    (hSign : ∀ t : ℝ, 0 < t → t ∉ s →
      0 ≤ (-1 : ℝ) ^ (s.filter (fun a => t < a)).card * w t)
    (hWitness : ∃ t : ℝ, 0 < t ∧ t ∉ s ∧ w t ≠ 0) :
    analyticOrderAt (mellin (fun t => (w t : ℂ))) 1 ≤ (s.card : ℕ∞) := by
  let P : ℝ[X] := ∏ a ∈ s, (X - C (Real.log a))
  have hd : P.natDegree < s.card + 1 := by
    apply Nat.lt_succ_of_le
    exact (natDegree_prod_le s (fun a => X - C (Real.log a))).trans (by simp)
  have expand (t : ℝ) :
      (∑ j ∈ Finset.range (s.card + 1), P.coeff j * (Real.log t ^ j * w t)) =
        P.eval (Real.log t) * w t := by
    rw [eval_eq_sum_range' hd, Finset.sum_mul]
    simp only [mul_assoc]
  have factors (t : ℝ) : P.eval (Real.log t) = ∏ a ∈ s, (Real.log t - Real.log a) := by
    simp [P, eval_prod]
  have hLoc := (Complex.continuous_ofReal.comp_continuousOn hCont).locallyIntegrableOn
    measurableSet_Ioi (μ := volume)
  refine analyticOrderAt_mellin_one_le_of_polynomial_test P.coeff hLoc hTop hBot ?_ ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht₀ : 0 < t := ht
    rw [expand, factors]
    by_cases hm : t ∈ s
    · rw [Finset.prod_eq_zero hm (by simp), zero_mul]
    have splitSign : (∏ a ∈ s, (Real.log t - Real.log a)) =
        (∏ a ∈ s, |Real.log t - Real.log a|) *
          (-1 : ℝ) ^ (s.filter (fun a => t < a)).card := by
      rw [← Finset.prod_const, Finset.prod_filter, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun a ha => ?_
      split
      · next h => rw [abs_of_nonpos (sub_nonpos.mpr (Real.log_le_log ht₀ h.le)), mul_neg_one, neg_neg]
      · next h => rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log (hs a ha) (le_of_not_gt h))), mul_one]
    rw [splitSign, mul_assoc]
    exact mul_nonneg (Finset.prod_nonneg fun _ _ => abs_nonneg _) (hSign t ht₀ hm)
  · obtain ⟨x, hx, hm, hw⟩ := hWitness
    have hp : P.eval (Real.log x) ≠ 0 := by
      rw [factors]
      refine Finset.prod_ne_zero_iff.mpr fun a ha => sub_ne_zero.mpr ?_
      rcases lt_or_gt_of_ne (show x ≠ a from fun e => hm (e.symm ▸ ha)) with h | h
      · exact (Real.log_lt_log hx h).ne
      · exact (Real.log_lt_log (hs a ha) h).ne'
    have hc : ContinuousAt (fun t => P.eval (Real.log t) * w t) x :=
      (P.continuous.continuousAt.comp (Real.continuousAt_log hx.ne')).mul
        (hCont.continuousAt (Ioi_mem_nhds hx))
    rw [Measure.restrict_apply' measurableSet_Ioi]
    refine Measure.measure_pos_of_mem_nhds volume
      (mem_of_superset (inter_mem (hc.eventually_ne (mul_ne_zero hp hw)) (Ioi_mem_nhds hx)) ?_)
    rintro t ⟨ht, ht₀⟩
    refine ⟨?_, ht₀⟩
    rw [Function.mem_support, expand]
    exact ht

#print axioms analyticOrderAt_mellin_one_le_of_finite_signs

end BSD
