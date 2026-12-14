module

public import BSDScaleDifference
public import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! A single log step imposes extra zeros. Incommensurate steps remove
this common-zero obstruction, without supplying a decomposition. -/

@[expose] public section
namespace BSD.Scale

open Complex

theorem zero_iff (u : ℝ) (s : ℂ) :
    symbol u s = 0 ↔ ∃ n : ℤ, (1-s)*u = n * (2 * Real.pi * I) := by
  rw [symbol, sub_eq_zero, eq_comm, exp_eq_one_iff]

theorem extra_zero {u : ℝ} (hu : u ≠ 0) :
    ∃ s : ℂ, s ≠ 1 ∧ ∀ (g : ℝ → ℂ) (r : ℕ), 0 < r → MellinConvergent g s →
      mellin ((diff u)^[r] g) s = 0 := by
  let z : ℂ := 2 * Real.pi * I
  have h : (u : ℂ) ≠ 0 := ofReal_ne_zero.mpr hu
  have hz : z ≠ 0 := by simp [z, Real.pi_ne_zero]
  refine ⟨1 - z/u, ?_, ?_⟩
  · exact fun he => div_ne_zero hz h (sub_eq_self.mp he)
  intro g r hr hg
  have he : symbol u (1 - z/u) = 0 := by
    refine (zero_iff _ _).mpr ⟨1, ?_⟩
    rw [sub_sub_cancel, div_mul_cancel₀ _ h, Int.cast_one, one_mul]
  rw [(iterate_transform u r hg).2, he, zero_pow hr.ne', zero_mul]

theorem no_common_zero {v : ℝ} (hv : Irrational v) (s : ℂ) :
    symbol 1 s = 0 ∧ symbol v s = 0 ↔ s = 1 := by
  constructor
  · rintro ⟨h1,h2⟩
    obtain ⟨m,hm⟩ := (zero_iff _ _).mp h1
    obtain ⟨n,hn⟩ := (zero_iff _ _).mp h2
    rw [ofReal_one, mul_one] at hm
    by_cases h : m = 0
    · rw [h, Int.cast_zero, zero_mul] at hm
      exact (sub_eq_zero.mp hm).symm
    have hz : (2 * Real.pi * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
    rw [hm, mul_right_comm] at hn
    have hh : (m : ℝ)*v = n := by exact_mod_cast mul_right_cancel₀ hz hn
    exact (hv.ne_rational n m ((eq_div_iff (by exact_mod_cast h : (m : ℝ) ≠ 0)).mpr
      ((mul_comm _ _).trans hh))).elim
  · rintro rfl
    simp [symbol]

theorem sqrt_two_pair (s : ℂ) :
    symbol 1 s = 0 ∧ symbol (Real.sqrt 2) s = 0 ↔ s = 1 :=
  no_common_zero irrational_sqrt_two s

#print axioms zero_iff
#print axioms extra_zero
#print axioms no_common_zero
#print axioms sqrt_two_pair

end BSD.Scale
