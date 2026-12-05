module

public import Curve389A1PeriodCertificate
import Mathlib.Tactic.Abel

/-! Period semantics of the three rational paths in the `T₂ + 2` rows. -/

@[expose] public section

namespace BSD.Curve389A1

open SparsePeriodCertificate

theorem evaluate_path {R : Type*} [Ring R] {potential : ℤ × ℤ → R} {period : ℕ → R}
    (hCusp : ∀ a b, SameCusp a b → potential a = potential b)
    (hEdge : EdgePeriods potential period) {start finish : ℤ × ℤ} {row : Row}
    (hPath : path start finish = some row) :
    evaluate period row = potential finish - potential start := by
  cases hStart : fromInfinity start with
  | none => simp [path, hStart] at hPath
  | some first =>
    cases hFinish : fromInfinity finish with
    | none => simp [path, hStart, hFinish] at hPath
    | some last =>
      have hRow : last ++ scale (-1) first = row := by simpa [path, hStart, hFinish] using hPath
      rw [← hRow, evaluate_append, evaluate_scale, evaluate_fromInfinity hCusp hEdge hStart,
        evaluate_fromInfinity hCusp hEdge hFinish, Int.cast_neg, Int.cast_one, neg_one_mul]
      abel

/-- The period of a row is the period of `2[i]` plus the three Hecke paths.
The rational coordinates are homogeneous, including the cusp at infinity. -/
def heckePeriodValue {R : Type*} [Ring R] (potential : ℤ × ℤ → R) (period : ℕ → R)
    (i : ℕ) : R :=
  let (a, c) : ℤ × ℤ := if i = 389 then (0, 1) else (-1, i)
  let (b, d) : ℤ × ℤ := if i = 389 then (1, 0) else (0, 1)
  2 * period i + ((potential (2 * b, d) - potential (2 * a, c)) +
    ((potential (b, 2 * d) - potential (a, 2 * c)) +
      (potential (b + d, 2 * d) - potential (a + c, 2 * c))))

theorem evaluate_heckeRow {R : Type*} [Ring R] {potential : ℤ × ℤ → R} {period : ℕ → R}
    (hCusp : ∀ a b, SameCusp a b → potential a = potential b)
    (hEdge : EdgePeriods potential period) {i : ℕ} {row : Row}
    (hRow : heckeRow i = some row) :
    evaluate period row = heckePeriodValue potential period i := by
  let start : ℤ × ℤ := if i = 389 then (0, 1) else (-1, i)
  let finish : ℤ × ℤ := if i = 389 then (1, 0) else (0, 1)
  let diagonal := path (2 * start.1, start.2) (2 * finish.1, finish.2)
  let even := path (start.1, 2 * start.2) (finish.1, 2 * finish.2)
  let odd := path (start.1 + start.2, 2 * start.2) (finish.1 + finish.2, 2 * finish.2)
  change (do
    let a ← diagonal
    let b ← even
    let c ← odd
    pure ((i, 2) :: (a ++ b ++ c))) = some row at hRow
  cases hDiag : diagonal with
  | none => simp [hDiag] at hRow
  | some a =>
    cases hEven : even with
    | none => simp [hDiag, hEven] at hRow
    | some b =>
      cases hOdd : odd with
      | none => simp [hDiag, hEven, hOdd] at hRow
      | some c =>
        have hr : (i, 2) :: (a ++ b ++ c) = row := by simpa [hDiag, hEven, hOdd] using hRow
        rw [← hr]
        change (↑(2 : ℤ) : R) * period i + evaluate period (a ++ b ++ c) = _
        rw [evaluate_append, evaluate_append, evaluate_path hCusp hEdge hDiag,
          evaluate_path hCusp hEdge hEven, evaluate_path hCusp hEdge hOdd]
        simp only [heckePeriodValue, start, finish, Int.cast_ofNat, add_assoc]

theorem winding_period_eq_zero_of_hecke_periods
    {R : Type*} [Ring R] [NoZeroDivisors R] [CharZero R]
    {potential : ℤ × ℤ → R} {period : ℕ → R}
    (hCusp : ∀ a b, SameCusp a b → potential a = potential b)
    (hEdge : EdgePeriods potential period)
    (hManin : ∀ i < 390, ∀ threeTerms row,
      maninRow i threeTerms = some row → evaluate period row = 0)
    (hHecke : ∀ i < 390, heckePeriodValue potential period i = 0) :
    period 389 = 0 := by
  apply winding_period_eq_zero period
  intro i row hRow
  by_cases hLow : i < 780
  · rw [periodRelation, ite_eq_left hLow] at hRow
    exact hManin (i / 2) (by omega) _ row hRow
  by_cases hHigh : i < 1170
  · rw [periodRelation, ite_eq_right hLow, ite_eq_left hHigh] at hRow
    exact (evaluate_heckeRow hCusp hEdge hRow).trans (hHecke (i - 780) (by omega))
  · simp [periodRelation, hLow, hHigh] at hRow

/-- The winding period is the difference between the potentials at the cusps
`∞` and `0`, with the orientation fixed by the determinant-one edge. -/
theorem infinity_potential_eq_zero_cusp_of_hecke_periods
    {R : Type*} [Ring R] [NoZeroDivisors R] [CharZero R]
    {potential : ℤ × ℤ → R} {period : ℕ → R}
    (hCusp : ∀ a b, SameCusp a b → potential a = potential b)
    (hEdge : EdgePeriods potential period)
    (hManin : ∀ i < 390, ∀ threeTerms row,
      maninRow i threeTerms = some row → evaluate period row = 0)
    (hHecke : ∀ i < 390, heckePeriodValue potential period i = 0) :
    potential (1, 0) = potential (0, 1) := by
  have hPeriod := winding_period_eq_zero_of_hecke_periods hCusp hEdge hManin hHecke
  have hEval : period 389 = potential (1, 0) - potential (0, 1) :=
    hEdge (0, 1) (1, 0) (Or.inl (by decide)) 389 (by decide)
  exact sub_eq_zero.mp (hEval.symm.trans hPeriod)

#print axioms evaluate_path
#print axioms evaluate_heckeRow
#print axioms winding_period_eq_zero_of_hecke_periods
#print axioms infinity_potential_eq_zero_cusp_of_hecke_periods

end BSD.Curve389A1
