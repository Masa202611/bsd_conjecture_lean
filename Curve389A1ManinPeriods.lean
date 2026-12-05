module

public import Curve389A1AnalyticRankCertificate
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The two Manin relations follow from endpoint differences of oriented edges. -/

@[expose] public section

namespace BSD.Curve389A1

open Filter SparsePeriodCertificate
open scoped Topology

private theorem period_of_det_one {R : Type*} [Ring R] {potential : ℤ × ℤ → R}
    {period : ℕ → R} (hEdge : EdgePeriods potential period) {u v : ℤ × ℤ} {j : ℕ}
    (hDet : v.1 * u.2 - u.1 * v.2 = 1) (hIndex : projectiveIndex v.2 u.2 = some j) :
    period j = potential v - potential u := by
  apply hEdge u v (Or.inl hDet) j
  simpa only [hDet, one_mul] using hIndex

/-- Both computed Manin rows have zero period. The two-term relation reverses
an edge, and the three-term relation traverses a triangle. -/
theorem evaluate_maninRow_eq_zero {R : Type*} [Ring R] {potential : ℤ × ℤ → R}
    {period : ℕ → R} (hCusp : ∀ u v, SameCusp u v → potential u = potential v)
    (hEdge : EdgePeriods potential period) {i : ℕ} (hi : i < 390)
    {threeTerms : Bool} {row : Row} (hRow : maninRow i threeTerms = some row) :
    evaluate period row = 0 := by
  let u : ℤ × ℤ := if i = 389 then (0, 1) else (-1, i)
  let v : ℤ × ℤ := if i = 389 then (1, 0) else (0, 1)
  have hDet : v.1 * u.2 - u.1 * v.2 = 1 := by
    by_cases h : i = 389 <;> simp [u, v, h]
  have hUV : bottomRow i = (v.2, u.2) := by
    by_cases h : i = 389 <;> simp [bottomRow, u, v, h]
  have hIndex : projectiveIndex v.2 u.2 = some i := by
    by_cases h : i = 389
    · subst i
      decide
    · have hLt : (i : ℤ) < 389 := by omega
      have hMod := Int.emod_eq_of_lt (show 0 ≤ (i : ℤ) by omega) hLt
      have hPow : powMod389 1 9 387 = 1 := by decide
      simp [u, v, h, projectiveIndex, hPow, hMod]
  have hBase := period_of_det_one hEdge hDet hIndex
  unfold maninRow at hRow
  rw [hUV] at hRow
  cases threeTerms with
  | false =>
    let w : ℤ × ℤ := (-v.1, -v.2)
    have hDet' : u.1 * w.2 - w.1 * u.2 = 1 := by
      dsimp [w]
      linear_combination hDet
    have hv : v ≠ (0, 0) := by
      intro h
      simp [h] at hDet
    have hw : w ≠ (0, 0) := by
      rcases v with ⟨x, y⟩
      simpa [w] using hv
    have hSame : SameCusp w v := ⟨hw, hv, by dsimp [w]; ring⟩
    cases hReverse : projectiveIndex u.2 (-v.2) with
    | none => simp [hReverse] at hRow
    | some j =>
      have hr : [(i, 1), (j, 1)] = row := by simpa [hReverse] using hRow
      have hj := period_of_det_one hEdge hDet' (show projectiveIndex u.2 w.2 = some j from hReverse)
      rw [hCusp w v hSame] at hj
      rw [← hr]
      simp only [evaluate, List.map_cons, List.sum_cons, List.map_nil, List.sum_nil,
        Int.cast_one, one_mul, add_zero, hBase, hj]
      abel
  | true =>
    let w : ℤ × ℤ := (-v.1 - u.1, -v.2 - u.2)
    have hDet' : u.1 * w.2 - w.1 * u.2 = 1 := by
      dsimp [w]
      linear_combination hDet
    have hDet'' : w.1 * v.2 - v.1 * w.2 = 1 := by
      dsimp [w]
      linear_combination hDet
    cases hFirst : projectiveIndex u.2 (-v.2 - u.2) with
    | none => simp [hFirst] at hRow
    | some j =>
      cases hSecond : projectiveIndex (-v.2 - u.2) v.2 with
      | none => simp [hFirst, hSecond] at hRow
      | some k =>
        have hr : [(i, 1), (j, 1), (k, 1)] = row := by
          simpa [hFirst, hSecond] using hRow
        have hj := period_of_det_one hEdge hDet' (show projectiveIndex u.2 w.2 = some j from hFirst)
        have hk := period_of_det_one hEdge hDet'' (show projectiveIndex w.2 v.2 = some k from hSecond)
        rw [← hr]
        simp only [evaluate, List.map_cons, List.sum_cons, List.map_nil, List.sum_nil,
          Int.cast_one, one_mul, add_zero, hBase, hj, hk]
        abel

/-- Use geometric edge periods directly in the rank-two implication. The Manin
relations are derived from the endpoints and need no separate hypothesis. -/
theorem analyticOrderAt_eq_two_of_edge_periods {F : ℂ → ℂ}
    (hAnalytic : AnalyticAt ℂ F 1)
    (hEven : (fun s => F (2 - s)) =ᶠ[𝓝 1] F)
    (hUpper : analyticOrderAt F 1 ≤ 2)
    {potential : ℤ × ℤ → ℂ} {period : ℕ → ℂ}
    (hCusp : ∀ u v, SameCusp u v → potential u = potential v)
    (hEdge : EdgePeriods potential period)
    (hHecke : ∀ i < 390, heckePeriodValue potential period i = 0)
    {normalization : ℂ} (hNormalization : normalization ≠ 0)
    (hCentralPeriod : potential (1, 0) - potential (0, 1) = normalization * F 1) :
    analyticOrderAt F 1 = 2 :=
  analyticOrderAt_eq_two_of_period_certificate hAnalytic hEven hUpper hCusp hEdge
    (fun _ hi _ _ h => evaluate_maninRow_eq_zero hCusp hEdge hi h)
    hHecke hNormalization hCentralPeriod

#print axioms evaluate_maninRow_eq_zero
#print axioms analyticOrderAt_eq_two_of_edge_periods

end BSD.Curve389A1
