module

public import BSDUniformTail
public import BSDHornerBound
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Tactic.Ring

/-! The approximating polynomial and the infinite remainder share a single
integer sequence. The first coefficient of the polynomial has index one. -/

@[expose] public section
namespace BSD.Horner
open Finset Set

def prefixList (a : ℕ → ℤ) (n : ℕ) := (List.range n).map (fun j => a (j+1))

theorem append_value (x : ℝ) (l : List ℤ) (z : ℤ) :
    value x (l ++ [z]) = value x l + (z : ℝ) * x^l.length := by
  induction l with
  | nil => simp [value]
  | cons b l ih =>
    simp only [List.cons_append, value, ih, List.length_cons, pow_succ]
    ring

theorem prefix_value (a : ℕ → ℤ) (n : ℕ) (x : ℝ) :
    value x (prefixList a n) = ∑ j ∈ range n, (a (j+1) : ℝ) * x^j := by
  induction n with
  | zero => simp [prefixList, value]
  | succ n ih =>
    unfold prefixList at *
    rw [List.range_succ, List.map_append, List.map_singleton, append_value, ih,
      List.length_map, List.length_range, sum_range_succ]

theorem join_series (a : ℕ → ℤ) (n : ℕ) (x y : ℝ)
    (h : HasSum (fun j : ℕ => (a (j+n+1) : ℝ) * x^(n+j)) y) :
    HasSum (fun j : ℕ => (a (j+1) : ℝ) * x^j) (value x (prefixList a n) + y) := by
  rw [← hasSum_nat_add_iff' n, prefix_value, add_sub_cancel_left]
  exact h.congr_fun fun j => by rw [Nat.add_comm n j]

theorem normalized_series (a : ℕ → ℤ) (u : ℕ → ℝ)
    (ha : ∀ j, u j = (a (j+5001) : ℝ))
    (hb : ∀ j, |u j| ≤ ((j : ℝ)+5001)^2) :
    ∃ Q : ℝ → ℝ, ContinuousOn Q (Icc 0 (992/1000)) ∧
      (∀ x ∈ Icc (0 : ℝ) (992/1000), HasSum (fun j : ℕ => (a (j+1) : ℝ) * x^j) (Q x)) ∧
      (∀ x ∈ Icc (0 : ℝ) (992/1000), HasSum (fun j : ℕ => u j * x^(5000+j))
        (Q x - value x (prefixList a 5000))) ∧
      ∀ x ∈ Ioo (0 : ℝ) (992/1000), HasSum
        (fun j : ℕ => ((j : ℝ)+5000)*u j*x^(4999+j))
        (deriv Q x - deriv (fun y => value y (prefixList a 5000)) x) := by
  obtain ⟨hc,hs,hd⟩ := uniform_tail5000 u hb
  let P := fun x : ℝ => value x (prefixList a 5000)
  have hp : Differentiable ℝ P := fun x => (derivative x _).differentiableAt
  refine ⟨fun x => P x + remainder5000 u x, hp.continuous.continuousOn.add hc, ?_, ?_, ?_⟩
  · intro x hx
    apply join_series
    exact (hs x hx).congr_fun fun j => by rw [ha, Nat.add_assoc]
  · intro x hx
    change HasSum _ (P x + remainder5000 u x - P x)
    rw [add_sub_cancel_left]
    exact hs x hx
  · intro x hx
    obtain ⟨hdiff,hval⟩ := hd x hx
    change HasSum _ (deriv (fun y => P y + remainder5000 u y) x - deriv P x)
    rw [deriv_fun_add (hp x) hdiff, add_sub_cancel_left]
    exact hval

#print axioms append_value
#print axioms prefix_value
#print axioms join_series
#print axioms normalized_series
end BSD.Horner
