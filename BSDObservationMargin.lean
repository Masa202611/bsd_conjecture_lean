module

public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Deterministic recovery with stage-dependent observations. -/

@[expose] public section

namespace BSD

/-- A test may be reused at several stages. The upper bound U measures the
discrepancy between two predictions, including any measurement error. -/
theorem recover_prefix_of_margin {ι : Type*} (N : ℕ) (P : ℕ → Prop)
    (gap U : ι → ℝ) (L B : ι → ℕ → ℝ)
    (observed : ∀ i, gap i ≤ U i)
    (signal : ∀ m ≤ N, (∀ j < m, P j) → ¬ P m → ∀ i, L i m ≤ gap i + B i m)
    (cover : ∀ m ≤ N, ∃ i, U i + B i m < L i m) :
    ∀ m ≤ N, P m := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm
    by_contra h
    obtain ⟨i, hi⟩ := cover m hm
    exact hi.not_ge ((signal m hm (fun j hj => ih j hj (hj.le.trans hm)) h i).trans
      (add_le_add (observed i) le_rfl))

/-- Two predictions compatible with the same reading may differ by twice
the measurement tolerance. -/
theorem common_reading_bound {X : Type*} [PseudoMetricSpace X] {x y z : X} {ε : ℝ}
    (hx : dist x z ≤ ε) (hy : dist y z ≤ ε) : dist x y ≤ 2 * ε := by
  rw [two_mul]
  exact (dist_triangle_right x y z).trans (add_le_add hx hy)

/-- At equality the two closed error balls can share a reading. -/
theorem margin_boundary :
    ∃ x y z : ℝ, x ≠ y ∧ |x-z| ≤ 1 ∧ |y-z| ≤ 1 ∧ |x-y| = 2 * (1 : ℝ) := by
  exact ⟨0, 2, 1, by norm_num⟩

#print axioms recover_prefix_of_margin
#print axioms common_reading_bound
#print axioms margin_boundary

end BSD
