module

public import BSDGridSynthesis

/-! A one-sided construction for every order. Moving the starting
atom moves the correction. No reflection symmetry is needed. -/

@[expose] public section
namespace BSD.Grid

open Finset

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

noncomputable def liftGrid (a : ℕ → V) : ℕ → ℕ → V
  | 0, n => a n
  | r+1, n => -∑ i ∈ range n, liftGrid a r i

noncomputable def defect (D : Module.End ℂ V) (b : V) : ℕ → ℕ → V
  | 0, _ => 0
  | r+1, n => b - D (∑ i ∈ range n, defect D b r i)

theorem telescope (D : Module.End ℂ V) (a : ℕ → V) (ha : ∀ i, D (a i) = a i - a (i+1))
    (n : ℕ) : D (∑ i ∈ range n, a i) = a 0 - a n := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, map_add, ih, ha]; abel

theorem lift_eq (D : Module.End ℂ V) (a : ℕ → V) (ha : ∀ i, D (a i) = a i - a (i+1))
    (r n : ℕ) : (D^r) (liftGrid a r n) = a n - defect D (a 0) r n := by
  induction r generalizing n with
  | zero => simp [liftGrid, defect]
  | succ r ih =>
    rw [liftGrid, defect, pow_succ', mul_apply_eq_comp, map_neg, map_neg, map_sum]
    simp only [ih, sum_sub_distrib, map_sub, telescope D a ha]
    abel

theorem finite_lift (D : Module.End ℂ V) (a : ℕ → V) (ha : ∀ i, D (a i) = a i - a (i+1))
    (r : ℕ) (s : Finset ℕ) (w : ℕ → ℂ) :
    (D^r) (∑ n ∈ s, w n • liftGrid a r n) =
      (∑ n ∈ s, w n • a n) - ∑ n ∈ s, w n • defect D (a 0) r n := by
  simp only [map_sum, map_smul, lift_eq D a ha, smul_sub, sum_sub_distrib]

theorem lift_mem (U : Submodule ℂ V) (a : ℕ → V) (ha : ∀ i, a i ∈ U) (r n : ℕ) :
    liftGrid a r n ∈ U := by
  induction r generalizing n with
  | zero => exact ha n
  | succ r ih =>
    rw [liftGrid]
    exact U.neg_mem (U.sum_mem fun i _ => ih i)

#print axioms telescope
#print axioms lift_eq
#print axioms finite_lift
#print axioms lift_mem

end BSD.Grid
