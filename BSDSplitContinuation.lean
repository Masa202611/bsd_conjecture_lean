module

public import BSDDeletePrime
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.NormNum

/-! Transfer across a single split Euler factor on the open right half-plane. -/

@[expose] public section
namespace BSD

open Complex

theorem split_denominator_ne_zero {p : ℕ} (hp : p.Prime) {s : ℂ} (hs : 0 < s.re) :
    1 - 1 / (p : ℂ)^s ≠ 0 := by
  have hi : 1 < ‖(p : ℂ)^s‖ := by
    rw [norm_natCast_cpow_of_re_ne_zero p hs.ne']
    exact Real.one_lt_rpow (by exact_mod_cast hp.one_lt) hs
  intro h
  have he := (sub_eq_zero.mp h).symm
  rw [one_div, inv_eq_one] at he
  simp [he] at hi

noncomputable def splitContinuation (p : ℕ) (c : ℂ) (F : ℂ → ℂ) (s : ℂ) : ℂ :=
  (1 - c / (p : ℂ)^s) * F s / (1 - 1 / (p : ℂ)^s)

theorem splitContinuation_regular {p : ℕ} (hp : p.Prime) (c : ℂ) {F : ℂ → ℂ}
    (hF : Differentiable ℂ F) (s : ℂ) (hs : 0 < s.re) :
    DifferentiableAt ℂ (splitContinuation p c F) s := by
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have he : DifferentiableAt ℂ (fun z : ℂ => (p : ℂ)^z) s :=
    differentiableAt_id.const_cpow (Or.inl hp0)
  have hn : (p : ℂ)^s ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl hp0)
  exact (((differentiableAt_const _).sub ((differentiableAt_const _).div he hn)).mul
    (hF s)).div ((differentiableAt_const _).sub ((differentiableAt_const _).div he hn))
    (split_denominator_ne_zero hp hs)

theorem splitContinuation_series {p : ℕ} (hp : p.Prime)
    {a b : ℕ → ℂ} {c : ℂ} {F : ℂ → ℂ} {s : ℂ} (hs : 0 < s.re)
    (ha : ∀ n : ℕ, n ≠ 0 → a (p*n) = c * a n)
    (hb : ∀ n : ℕ, n ≠ 0 → b (p*n) = b n)
    (away : ∀ n : ℕ, ¬ p ∣ n → a n = b n)
    (hF : HasSum (fun n : ℕ => a n / (n : ℂ)^s) (F s)) :
    LSeriesHasSum b s (splitContinuation p c F s) := by
  have h0 : s ≠ 0 := fun h => by simp [h] at hs
  have H := (summable_restore_split hp hs hF.summable away hb).hasSum
  have h1 := hasSum_delete_prime hp.pos h0 ha hF
  have h2 := hasSum_delete_prime hp.pos h0 (a := b) (c := 1)
    (fun n hn => by rw [one_mul, hb n hn]) H
  have ht : splitContinuation p c F s = ∑' n : ℕ, b n / (n : ℂ)^s := by
    unfold splitContinuation
    apply (div_eq_iff (split_denominator_ne_zero hp hs)).mpr
    rw [mul_comm _ (1 - 1 / (p : ℂ)^s)]
    refine HasSum.unique (h1.congr_fun ?_) h2
    intro n
    by_cases hd : p ∣ n
    · simp [hd]
    · simp [hd, away n hd]
  rw [ht]
  exact H.congr_fun (LSeries.term_of_ne_zero' h0 b)

#print axioms split_denominator_ne_zero
#print axioms splitContinuation_regular
#print axioms splitContinuation_series

end BSD
