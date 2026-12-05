module

public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Data.Int.Cast.Lemmas

/-! An integer linear-combination checker for sparse period relations. -/

@[expose] public section

namespace BSD.SparsePeriodCertificate

abbrev Row := List (ℕ × ℤ)

def evaluate {R : Type*} [Ring R] (period : ℕ → R) (row : Row) : R :=
  (row.map fun (i, n) => (n : R) * period i).sum

def scale (n : ℤ) (row : Row) : Row := row.map fun (i, m) => (i, n * m)

@[simp] theorem evaluate_append {R : Type*} [Ring R] (period : ℕ → R) (a b : Row) :
    evaluate period (a ++ b) = evaluate period a + evaluate period b := by
  simp [evaluate, List.sum_append]

@[simp] theorem evaluate_scale {R : Type*} [Ring R] (period : ℕ → R) (n : ℤ) (row : Row) :
    evaluate period (scale n row) = (n : R) * evaluate period row := by
  induction row with
  | nil => simp [evaluate, scale]
  | cons p row ih =>
    rcases p with ⟨i, m⟩
    simp only [scale, List.map_cons, evaluate, List.sum_cons] at ih ⊢
    rw [ih, Int.cast_mul, mul_add, mul_assoc]

def combineHead (term : ℕ × ℤ) : Row → Row
  | [] => [term]
  | head :: rest =>
    if term.1 = head.1 then
      if term.2 + head.2 = 0 then rest else (term.1, term.2 + head.2) :: rest
    else term :: head :: rest

private theorem evaluate_combineHead {R : Type*} [Ring R] (period : ℕ → R)
    (term : ℕ × ℤ) (row : Row) :
    evaluate period (combineHead term row) = evaluate period (term :: row) := by
  rcases term with ⟨i, n⟩
  cases row with
  | nil => rfl
  | cons head rest =>
    rcases head with ⟨j, m⟩
    by_cases h : i = j
    · subst j
      by_cases hz : n + m = 0
      · simp [combineHead, hz, evaluate, ← add_assoc, ← add_mul, ← Int.cast_add]
      · simp [combineHead, hz, evaluate, add_mul, add_assoc]
    · simp [combineHead, h]

def insertTerm (term : ℕ × ℤ) : Row → Row
  | [] => [term]
  | head :: rest =>
    if term.1 < head.1 then term :: head :: rest else
      if term.1 = head.1 then combineHead term (head :: rest)
      else head :: insertTerm term rest

private theorem evaluate_insertTerm {R : Type*} [Ring R] (period : ℕ → R)
    (term : ℕ × ℤ) (row : Row) :
    evaluate period (insertTerm term row) = evaluate period (term :: row) := by
  induction row with
  | nil => rfl
  | cons head rest ih =>
    by_cases hlt : term.1 < head.1
    · rw [insertTerm, ite_eq_left hlt]
    by_cases heq : term.1 = head.1
    · rw [insertTerm, ite_eq_right hlt, ite_eq_left heq, evaluate_combineHead]
    · rw [insertTerm, ite_eq_right hlt, ite_eq_right heq]
      simp only [evaluate, List.map_cons, List.sum_cons] at ih ⊢
      rw [ih]
      exact add_left_comm _ _ _

def normalize (row : Row) : Row := row.foldr insertTerm []

theorem evaluate_normalize {R : Type*} [Ring R] (period : ℕ → R) (row : Row) :
    evaluate period (normalize row) = evaluate period row := by
  unfold normalize
  induction row with
  | nil => rfl
  | cons term row ih =>
    rw [List.foldr_cons, evaluate_insertTerm]
    simp only [evaluate, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]

def checkedSum (rel : ℕ → Option Row) : Row → Option Row
  | [] => some []
  | (i, n) :: rest => do
    let row ← rel i
    let tail ← checkedSum rel rest
    pure (scale n row ++ tail)

theorem evaluate_checkedSum_eq_zero {R : Type*} [Ring R] (period : ℕ → R)
    {rel : ℕ → Option Row} {witness total : Row}
    (hSum : checkedSum rel witness = some total)
    (hRel : ∀ i row, rel i = some row → evaluate period row = 0) :
    evaluate period total = 0 := by
  induction witness generalizing total with
  | nil => simpa [checkedSum, evaluate] using congrArg (Option.map (evaluate period)) hSum.symm
  | cons term rest ih =>
    rcases term with ⟨i, n⟩
    cases hRow : rel i with
    | none => simp [checkedSum, hRow] at hSum
    | some row =>
      cases hTail : checkedSum rel rest with
      | none => simp [checkedSum, hRow, hTail] at hSum
      | some tail =>
        have hTotal : scale n row ++ tail = total := by
          simpa [checkedSum, hRow, hTail] using hSum
        rw [← hTotal, evaluate_append, evaluate_scale, hRel i row hRow,
          ih hTail, mul_zero, add_zero]

#print axioms evaluate_normalize
#print axioms evaluate_checkedSum_eq_zero

end BSD.SparsePeriodCertificate
