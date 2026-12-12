module

public import BSDLocalPrecision
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.NormNum

/-! Choosing tests without charging twice for a reused observation. -/

@[expose] public section

namespace BSD

/-- A feasible row for every stage yields a finite set of observations
within the sum of stage budgets. No optimality is claimed. -/
theorem select_observations_with_budget {ι : Type*} (s : Finset ℕ)
    (covers : ι → ℕ → Prop) (cost : ι → ℕ) (budget : ℕ → ℕ)
    (h : ∀ j ∈ s, ∃ i, covers i j ∧ cost i ≤ budget j) :
    ∃ t : Finset ι, (∑ i ∈ t, cost i) ≤ (∑ j ∈ s, budget j) ∧
      ∀ j ∈ s, ∃ i ∈ t, covers i j := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨∅, by simp⟩
  | @insert j s hj ih =>
    obtain ⟨i, hi, hc⟩ := h j (Finset.mem_insert_self _ _)
    obtain ⟨t, ht, he⟩ := ih (fun k hk => h k (Finset.mem_insert_of_mem hk))
    refine ⟨insert i t, ?_, ?_⟩
    · rw [Finset.sum_insert hj]
      by_cases hm : i ∈ t
      · rw [Finset.insert_eq_of_mem hm]
        exact ht.trans (Nat.le_add_left _ _)
      · rw [Finset.sum_insert hm]
        exact Nat.add_le_add hc ht
    · intro k hk
      rcases Finset.mem_insert.mp hk with rfl | hk
      · exact ⟨i, Finset.mem_insert_self _ _, hi⟩
      obtain ⟨l, hl, hlk⟩ := he k hk
      exact ⟨l, Finset.mem_insert_of_mem hl, hlk⟩

/-- A row need only have the prescribed leading term at the stages assigned
to it. Higher-order interference is allowed to depend on the input. -/
theorem recover_filtered_local_data {ι : Type*} {p : ℕ} (hp : 1 < p)
    (N : ℕ) (a k : ι → ℕ) (row : ι → ℕ → ℕ) (useAt : ι → ℕ → Prop)
    (cover : ∀ m ≤ N, ∃ i, useAt i m)
    (depth : ∀ i m, useAt i m → a i + (m+1) ≤ k i)
    (shape : ∀ i m, useAt i m → ∀ x, p ^ m ∣ x →
      ∃ t : ℕ, row i x = p ^ a i * x + p ^ (a i + (m+1)) * t)
    (x : ℕ) (zero : ∀ i, p ^ k i ∣ row i x) : p ^ (N+1) ∣ x := by
  classical
  let gap := fun i => if p ^ k i ∣ row i x then (0 : ℝ) else 1
  let L := fun i m => if useAt i m then (1 : ℝ) else 0
  refine recover_prefix_of_margin N (fun j => p ^ (j+1) ∣ x) gap (fun _ => 0)
    L (fun _ _ => 0) (fun i => by simp [gap, zero i]) ?_ ?_ N le_rfl
  · intro m _ prev hbad i
    by_cases hi : useAt i m
    · have hx : p ^ m ∣ x := by
        cases m with
        | zero => simp
        | succ j => exact prev j (Nat.lt_succ_self j)
      obtain ⟨t, ht⟩ := shape i m hi x hx
      have hn : ¬ p ^ k i ∣ row i x := by
        intro h
        have hd := (pow_dvd_pow p (depth i m hi)).trans h
        rw [ht] at hd
        have hdiv := Nat.dvd_sub hd (dvd_mul_right (p ^ (a i + (m+1))) t)
        rw [Nat.add_sub_cancel] at hdiv
        rw [pow_add] at hdiv
        exact hbad (Nat.dvd_of_mul_dvd_mul_left (pow_pos (by omega : 0 < p) _) hdiv)
      simp [L, hi, gap, hn]
    · simp [L, hi, gap, zero i]
  · intro m hm
    obtain ⟨i, hi⟩ := cover m hm
    exact ⟨i, by simp [L, hi]⟩

#print axioms select_observations_with_budget
#print axioms recover_filtered_local_data

end BSD
