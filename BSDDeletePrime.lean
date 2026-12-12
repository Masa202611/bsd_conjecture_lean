module

public import Mathlib.NumberTheory.LSeries.Basic
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Data.Nat.PadicValNat
import Mathlib.Tactic.Ring

/-! Removing one geometric Euler factor without identifying its coefficient. -/

@[expose] public section
namespace BSD

open Complex

theorem mul_prime_of_powers {p : ℕ} (hp : p.Prime) {a : ℕ → ℂ}
    (hm : ∀ m n : ℕ, m.Coprime n → a (m*n) = a m * a n)
    {c : ℂ} (hpow : ∀ j : ℕ, a (p^(j+1)) = c * a (p^j)) (n : ℕ) (hn : n ≠ 0) :
    a (p*n) = c * a n := by
  let m := n.divMaxPow p
  let j := padicValNat p n
  have hc : Nat.Coprime p m := hp.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_divMaxPow hp.one_lt hn)
  have hd : p^j*m = n := by rw [mul_comm]; exact Nat.divMaxPow_mul_pow_padicValNat p n
  rw [← hd, ← mul_assoc, ← pow_succ', hm _ _ (hc.pow_left (j+1)), hpow,
    hm _ _ (hc.pow_left j), mul_assoc]

/-- Erase the terms with index divisible by p. -/
theorem hasSum_delete_prime {a : ℕ → ℂ} {p : ℕ} (hp : 0 < p)
    {c s A : ℂ} (hs : s ≠ 0)
    (h : ∀ n : ℕ, n ≠ 0 → a (p*n) = c * a n)
    (ha : HasSum (fun n : ℕ => a n / (n : ℂ)^s) A) :
    HasSum (fun n : ℕ => if p ∣ n then 0 else a n / (n : ℂ)^s)
      ((1 - c / (p : ℂ)^s) * A) := by
  let g := fun n : ℕ => if p ∣ n then a n / (n : ℂ)^s else 0
  have hi : Function.Injective (fun n : ℕ => p*n) :=
    fun _ _ he => Nat.eq_of_mul_eq_mul_left hp he
  have hg : HasSum g (c / (p : ℂ)^s * A) := by
    refine (hi.hasSum_iff (f := g) ?_).mp ?_
    · intro n hn
      apply ite_eq_right
      rintro ⟨k, hk⟩
      exact hn ⟨k, hk.symm⟩
    · refine (ha.mul_left _).congr_fun fun n => ?_
      simp only [Function.comp_apply, g, dvd_mul_right, ite_true]
      by_cases hn : n = 0
      · simp [hn, zero_cpow hs]
      rw [h n hn, Nat.cast_mul, natCast_mul_cpow, div_mul_div_comm]
  rw [sub_mul, one_mul]
  refine (ha.sub hg).congr_fun fun n => ?_
  by_cases hd : p ∣ n <;> simp [g, hd]

theorem summable_restore_split {p : ℕ} (hp : p.Prime) {a b : ℕ → ℂ}
    {s : ℂ} (hs : 0 < s.re)
    (ha : Summable (fun n : ℕ => a n / (n : ℂ)^s))
    (away : ∀ n : ℕ, ¬ p ∣ n → a n = b n)
    (hb : ∀ n : ℕ, n ≠ 0 → b (p*n) = b n) :
    Summable (fun n : ℕ => b n / (n : ℂ)^s) := by
  have h0 : s ≠ 0 := fun h => by simp [h] at hs
  have hi : ‖((p : ℂ)^s)⁻¹‖ < 1 := by
    rw [norm_inv, norm_natCast_cpow_of_re_ne_zero p hs.ne']
    exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by exact_mod_cast hp.one_lt) hs)
  have hprod := summable_mul_of_summable_norm
    (summable_geometric_of_norm_lt_one hi).norm ha.norm
  let idx (n : ℕ) := (padicValNat p n, n.divMaxPow p)
  have hd (n : ℕ) : p^(idx n).1 * (idx n).2 = n := by
    rw [mul_comm]; exact Nat.divMaxPow_mul_pow_padicValNat p n
  have hinj : Function.Injective idx := by
    intro m n e
    exact (hd m).symm.trans ((congrArg (fun x : ℕ × ℕ => p^x.1*x.2) e).trans (hd n))
  have eq (j m : ℕ) (hm : m ≠ 0) : b (p^j*m) = b m := by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ', mul_assoc, hb _ (mul_ne_zero (pow_ne_zero _ hp.ne_zero) hm), ih]
  have pw (j : ℕ) : ((p : ℂ)^s)^j = ((p^j : ℕ) : ℂ)^s := by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ', pow_succ' p, Nat.cast_mul, natCast_mul_cpow, ih]
  refine (hprod.comp_injective hinj).congr fun n => ?_
  change ((p : ℂ)^s)⁻¹ ^ (idx n).1 * (a (idx n).2 / ((idx n).2 : ℂ)^s) = _
  by_cases hn : n = 0
  · simp [hn, idx, zero_cpow h0]
  have hnd : ¬ p ∣ (idx n).2 := Nat.not_dvd_divMaxPow hp.one_lt hn
  have hm : (idx n).2 ≠ 0 := fun h => hnd (h.symm ▸ dvd_zero p)
  have he := eq (idx n).1 (idx n).2 hm
  rw [hd] at he
  have den : (n : ℂ)^s = ((p^(idx n).1 : ℕ) : ℂ)^s * ((idx n).2 : ℂ)^s := by
    rw [← natCast_mul_cpow, ← Nat.cast_mul, hd]
  rw [he, den, away _ hnd, inv_pow, pw, div_eq_mul_inv, div_eq_mul_inv, mul_inv]
  ring

#print axioms mul_prime_of_powers
#print axioms hasSum_delete_prime
#print axioms summable_restore_split

end BSD
