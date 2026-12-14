module

public import BSDScaleDifference
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Finite primitives of a symmetric grid. All identities are algebraic,
before imposing any topology or analytic conditions on the grid atoms. -/

@[expose] public section
namespace BSD.Grid

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

noncomputable def pair (a : ℤ → V) (n : ℕ) : V := a n + a (-(n : ℤ))

noncomputable def shift (a : ℤ → V) (k : ℤ) := a (k-1)

/-- Discrete second primitive with a prescribed first step. -/
noncomputable def integrate (seed : V) (b : ℕ → V) : ℕ → V
  | 0 => 0
  | 1 => seed
  | n+2 => (2 : ℂ) • integrate seed b (n+1) - integrate seed b n + b (n+1)

noncomputable def second (a : ℤ → V) := integrate (a (-1)) (pair (shift a))
noncomputable def fourth (a : ℤ → V) := integrate 0 (second (shift a))

variable (D : V →ₗ[ℂ] V) (a : ℤ → V) (ha : ∀ i, D (a i) = a i - a (i+1))

include ha in
theorem second_eq (n : ℕ) :
    D (D (second a n)) = pair a n - pair a 0 := by
  induction n using Nat.twoStepInduction with
  | zero => simp [second, integrate]
  | one =>
    norm_num [second, integrate, pair, ha]
    module
  | more n h0 h1 =>
    rw [show second a (n+2) = (2 : ℂ) • second a (n+1) - second a n +
        pair (shift a) (n+1) by simp only [second, integrate]]
    simp only [map_add, map_sub, map_smul, h0, h1]
    simp only [pair, shift, map_add, map_sub, ha]
    push_cast
    ring_nf
    module

include ha in
theorem fourth_eq (n : ℕ) :
    D (D (D (D (fourth a n)))) =
      pair a n - pair a 0 - (n : ℂ)^2 • (pair a 1 - pair a 0) := by
  have hh (i : ℤ) : D (shift a i) = shift a i - shift a (i+1) := by
    simp only [shift, ha, sub_add_cancel, add_sub_cancel_right]
  induction n using Nat.twoStepInduction with
  | zero => simp [fourth, integrate]
  | one => simp [fourth, integrate]
  | more n h0 h1 =>
    have h := second_eq D (shift a) hh (n+1)
    rw [show fourth a (n+2) = (2 : ℂ) • fourth a (n+1) - fourth a n +
        second (shift a) (n+1) by simp only [fourth, integrate]]
    simp only [map_add, map_sub, map_smul, h0, h1, h]
    simp only [pair, shift, map_add, map_sub, ha]
    push_cast
    ring_nf
    module

/-- Place the correction at a freely chosen nonzero anchor. -/
noncomputable def primitive (a : ℤ → V) (m n : ℕ) :=
  fourth a n - ((n : ℂ)^2 / (m : ℂ)^2) • fourth a m

include ha in
theorem anchor_eq (m n : ℕ) (hm : m ≠ 0) :
    D (D (D (D (primitive a m n)))) = pair a n - pair a 0 -
      ((n : ℂ)^2 / (m : ℂ)^2) • (pair a m - pair a 0) := by
  have hc : (m : ℂ)^2 ≠ 0 := pow_ne_zero _ (by exact_mod_cast hm)
  simp only [primitive, map_sub, map_smul, fourth_eq D a ha, smul_sub, smul_smul,
    div_mul_cancel₀ _ hc]
  abel

#print axioms second_eq
#print axioms fourth_eq
#print axioms anchor_eq

end BSD.Grid
