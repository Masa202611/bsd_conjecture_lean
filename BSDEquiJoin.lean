module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Ring

/-! One digit of an integer product counts equal keys with multiplicity. -/

@[expose] public section
namespace BSD.EquiJoin
open Finset

private def Tracks (B D n z c : ℕ) : Prop :=
  ∃ l h : ℕ, z = l + D * (c + B*h) ∧ l*B ≤ n*D ∧ c ≤ n

private theorem tracks_add {B D n m z w c d : ℕ}
    (h : Tracks B D n z c) (k : Tracks B D m w d) :
    Tracks B D (n+m) (z+w) (c+d) := by
  obtain ⟨l,r,he,hl,hc⟩ := h
  obtain ⟨a,b,hf,ha,hd⟩ := k
  exact ⟨l+a,r+b,by rw [he,hf]; ring, by rw [add_mul,add_mul]; exact Nat.add_le_add hl ha,
    Nat.add_le_add hc hd⟩

private theorem tracks_pow {B k i j : ℕ} (hB : 0 < B) (hj : j ≤ k) :
    Tracks B (B^k) 1 (B^i * B^(k-j)) (if i = j then 1 else 0) := by
  rw [← pow_add]
  by_cases he : i = j
  · subst i
    exact ⟨0,0,by simp [Nat.add_sub_of_le hj],by simp,by simp⟩
  rw [ite_eq_right he]
  by_cases hl : i < j
  · refine ⟨B^(i+(k-j)),0,by simp,?_,by decide⟩
    rw [← pow_succ, one_mul]
    exact Nat.pow_le_pow_right hB (by omega)
  · let r := i+(k-j)-(k+1)
    refine ⟨0,B^r,?_,by simp,by decide⟩
    rw [show i+(k-j) = k+1+r by unfold r; omega, pow_add, pow_succ]
    simp [mul_assoc]

private theorem tracks_sum {ι : Type*} {B D : ℕ} (s : Finset ι) (z c : ι → ℕ)
    (h : ∀ x, Tracks B D 1 (z x) (c x)) :
    Tracks B D s.card (∑ x ∈ s, z x) (∑ x ∈ s, c x) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0,0,by simp,by simp,by simp⟩
  | @insert x s hx ih =>
    rw [sum_insert hx, sum_insert hx, card_insert_of_notMem hx, Nat.add_comm s.card 1]
    exact tracks_add (h x) ih

/-- The left keys can be arbitrary naturals. Only the reversed column
needs an upper bound. No injectivity or uniformity of the keys is needed. -/
theorem count_matches {α β : Type*} [Fintype α] [Fintype β]
    (u : α → ℕ) (v : β → ℕ) (B k : ℕ)
    (hB : Fintype.card α * Fintype.card β < B) (hv : ∀ y, v y ≤ k) :
    (∑ x, B^(u x)) * (∑ y, B^(k-v y)) / B^k % B =
      Fintype.card {xy : α × β // u xy.1 = v xy.2} := by
  have hb : 0 < B := Nat.zero_lt_of_lt hB
  have hd : 0 < B^k := Nat.pow_pos hb
  obtain ⟨l,r,he,hl,hc⟩ := tracks_sum (B := B) (D := B^k) (univ : Finset (α × β))
    (fun xy => B^(u xy.1) * B^(k-v xy.2))
    (fun xy => if u xy.1 = v xy.2 then 1 else 0)
    (fun xy => tracks_pow hb (hv xy.2))
  have hn : (univ : Finset (α × β)).card < B := by
    simpa only [card_univ, Fintype.card_prod] using hB
  have hlt : l < B^k := by
    apply Nat.lt_of_mul_lt_mul_right (a := B)
    exact hl.trans_lt ((Nat.mul_lt_mul_of_pos_right hn hd).trans_eq (mul_comm B _))
  rw [show (∑ x, B^(u x)) * (∑ y, B^(k-v y)) =
      ∑ xy : α × β, B^(u xy.1) * B^(k-v xy.2) by
        rw [Fintype.sum_prod_type, Finset.sum_mul]; simp only [Finset.mul_sum],
      he, Nat.add_mul_div_left _ _ hd, Nat.div_eq_of_lt hlt, zero_add,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hc.trans_lt hn)]
  simp [Fintype.card_subtype]

#print axioms count_matches
end BSD.EquiJoin
