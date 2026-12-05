module

public import Mathlib.NumberTheory.ArithmeticFunction.LFunction
import Mathlib.Order.Filter.AtTopBot.Basic

/-! Extracting a single local factor from a formal Euler product. -/

@[expose] public section

open ArithmeticFunction Filter

namespace BSD

variable {R : Type*} [CommSemiring R]

private theorem mul_agrees_on_divisors {a b c d : ArithmeticFunction R} {n : ℕ}
    (ha : ∀ m, m ∣ n → a m = b m) (hc : ∀ m, m ∣ n → c m = d m) : (a * c) n = (b * d) n := by
  rw [ArithmeticFunction.mul_apply, ArithmeticFunction.mul_apply]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [ha _ (Nat.dvd_of_mem_divisors (Nat.fst_mem_divisors_of_mem_antidiagonal hi)),
      hc _ (Nat.dvd_of_mem_divisors (Nat.snd_mem_divisors_of_mem_antidiagonal hi))]

private theorem factor_eq_one_on_divisors {q n : ℕ} (hq : 1 < q) (P : PowerSeries R)
    (hP : P.constantCoeff = 1) (h : ¬q ∣ n) {m : ℕ} (hm : m ∣ n) :
    ofPowerSeries q P m = (1 : ArithmeticFunction R) m := by
  by_cases hm1 : m = 1
  · simp [hm1, hP]
  rw [ofPowerSeries_apply hq, Function.extend_apply', Pi.zero_apply, one_apply_ne hm1]
  rintro ⟨k, hk⟩
  cases k with
  | zero => exact hm1 (by simpa using hk.symm)
  | succ k =>
      apply h
      exact (hk ▸ dvd_pow_self q (Nat.succ_ne_zero k)).trans hm

/-- If every other base fails to divide `p^j`, the coefficient of the Euler
product at `p^j` comes entirely from the specified factor of base `p`. -/
theorem eulerProduct_coeff_at_pow_of_unique_base {ι : Type*} (q : ι → ℕ) [Northcott q]
    (P : ι → PowerSeries R) (hP : ∀ i, (P i).constantCoeff = 1) (i₀ : ι)
    {p : ℕ} (hp : 1 < p) (hi₀ : q i₀ = p) (hq : ∀ i, 1 < q i) (j : ℕ)
    (hOther : ∀ i ≠ i₀, ¬ q i ∣ p ^ j) :
    eulerProduct (fun i => ofPowerSeries (q i) (P i)) (p ^ j) = (P i₀).coeff j := by
  classical
  let f (i : ι) := ofPowerSeries (q i) (P i)
  have hRest (s : Finset ι) (hs : i₀ ∉ s) {m : ℕ} (hm : m ∣ p ^ j) :
      (∏ i ∈ s, f i) m = (1 : ArithmeticFunction R) m := by
    induction s using Finset.induction_on generalizing m with
    | empty => simp
    | insert i s hi ih =>
        have hii : i ≠ i₀ := by
          intro heq
          exact hs (heq ▸ Finset.mem_insert_self i s)
        have hs' : i₀ ∉ s := fun h => hs (Finset.mem_insert_of_mem h)
        rw [Finset.prod_insert hi, ← one_mul (1 : ArithmeticFunction R)]
        exact mul_agrees_on_divisors
          (fun d hd => factor_eq_one_on_divisors (hq i) (P i) (hP i) (hOther i hii) (hd.trans hm))
          (fun d hd => ih hs' (hd.trans hm))
  have hEvent := tendsTo_eulerProduct_ofPowerSeries q P hP (p ^ j)
  obtain ⟨s, hs, hAt⟩ := ((eventually_ge_atTop ({i₀} : Finset ι)).and hEvent).exists
  have hMem : i₀ ∈ s := hs (Finset.mem_singleton_self i₀)
  change (∏ i ∈ s, f i) (p ^ j) = eulerProduct f (p ^ j) at hAt
  have hSingle : (∏ i ∈ s, f i) (p ^ j) = f i₀ (p ^ j) := by
    rw [← Finset.mul_prod_erase s f hMem]
    calc
      _ = (f i₀ * 1) (p ^ j) := mul_agrees_on_divisors (fun _ _ => rfl)
        (fun d hd => hRest (s.erase i₀) (Finset.notMem_erase i₀ s) hd)
      _ = _ := by rw [mul_one]
  rw [← hAt, hSingle, show f i₀ = ofPowerSeries p (P i₀) by simp [f, hi₀],
    ofPowerSeries_apply_pow hp]

#print axioms eulerProduct_coeff_at_pow_of_unique_base

end BSD
