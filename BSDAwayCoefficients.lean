module

public import BSDIntegralEuler
public import ElevenA1ArithmeticInput

/-! Coefficient agreement away from the conductor, independent of the bad Euler factors. -/

@[expose] public section

namespace BSD

open UpperHalfPlane WeierstrassCurve

variable (W : WeierstrassCurve ℤ)

/-- Only the primes dividing the requested index need to be checked. -/
theorem coefficient_from_prime_divisors (a : ℕ → ℂ)
    (ho : a 1 = 1)
    (hm : ∀ m n : ℕ, m.Coprime n → a (m*n) = a m * a n)
    (n : ℕ) (hn : n ≠ 0)
    (localData : ∀ p : ℕ, p.Prime → p ∣ n →
      ¬ (p : ℤ) ∣ W.Δ ∧ a p = (integralTrace W p : ℂ) ∧
      ∀ j : ℕ, a (p^(j+2)) = a p * a (p^(j+1)) - (p : ℂ) * a (p^j)) :
    a n = ((W.map (Int.castRingHom ℚ)).LFunction n : ℂ) := by
  let E := W.map (Int.castRingHom ℚ)
  let b : ℕ → ℂ := fun n => (E.LFunction n : ℂ)
  have hb := E.LFunction_isMultiplicative
  have hb1 : b 1 = 1 := by simp [b, hb.map_one]
  have hbm (u v : ℕ) (h : u.Coprime v) : b (u*v) = b u * b v := by
    simp [b, hb.map_mul_of_coprime h]
  have powEq (p : ℕ) (hp : p.Prime) (hd : p ∣ n) (j : ℕ) : a (p^j) = b (p^j) := by
    obtain ⟨good, ht, hr⟩ := localData p hp hd
    let P := PowerSeries.invOfUnit (integralEuler W p).toPowerSeries 1
    have hc (k : ℕ) : b (p^k) = (↑(PowerSeries.coeff (R := ℤ) k P) : ℂ) :=
      congrArg (fun x : ℤ => (x : ℂ)) (integral_coeff_prime_power W hp good k)
    obtain ⟨_, h1, hrec⟩ := quadraticEuler_coefficients (integralTrace W p) (p : ℤ)
    have hP : P = PowerSeries.invOfUnit (1 - PowerSeries.C (integralTrace W p) * PowerSeries.X +
        PowerSeries.C (p : ℤ) * PowerSeries.X ^ 2) 1 := by
      simp only [P, integralEuler, Polynomial.coe_add, Polynomial.coe_sub,
        Polynomial.coe_one, Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_X,
        Polynomial.coe_pow]
    induction j using Nat.twoStepInduction with
    | zero => simp only [pow_zero, ho, hb1]
    | one => rw [hc 1, hP, h1, pow_one, ht]
    | more j h0 hnext =>
      rw [hr j, ht, h0, hnext, hc j, hc (j+1), hc (j+2), hP, hrec j]
      simp
  change a n = b n
  rw [Nat.multiplicative_factorization a hm ho hn, Nat.multiplicative_factorization b hbm hb1 hn]
  exact Finsupp.prod_congr fun p hp =>
    powEq p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp) _

/-- The conclusion retains the recurrence at bad primes for later use. -/
theorem coefficients_away_of_exact_level (h : ExactLevelData W) :
    ∃ N : ℕ, Squarefree N ∧ (∀ p : ℕ, p.Prime → (p ∣ N ↔ (p : ℤ) ∣ W.Δ)) ∧
    ∃ f : CuspForm (gammaLevel N) 2,
    let a := fun n => (qExpansion 1 f).coeff n
    a 1 = 1 ∧ (∀ m n : ℕ, m.Coprime n → a (m*n) = a m * a n) ∧
    (∀ p j : ℕ, p.Prime → ¬ p ∣ N →
      a (p^(j+2)) = a p * a (p^(j+1)) - (p : ℂ) * a (p^j)) ∧
    (∀ p j : ℕ, p.Prime → p ∣ N → a (p^(j+2)) = a p * a (p^(j+1))) ∧
    ∀ n : ℕ, n ≠ 0 → n.Coprime N → a n = ((W.map (Int.castRingHom ℚ)).LFunction n : ℂ) := by
  obtain ⟨N, hs, supp, f, ho, hm, hg, bad, ht⟩ := h
  refine ⟨N, hs, supp, f, ho, hm, hg, bad, fun n hn hc =>
    coefficient_from_prime_divisors W (fun j => (qExpansion 1 f).coeff j) ho hm n hn ?_⟩
  intro p hp hd
  have hnd : ¬ p ∣ N := by
    intro hdiv
    have hpn := Nat.dvd_gcd hd hdiv
    rw [hc.gcd_eq_one] at hpn
    exact hp.ne_one (Nat.eq_one_of_dvd_one hpn)
  have good : ¬ (p : ℤ) ∣ W.Δ := fun h => hnd ((supp p hp).mpr h)
  refine ⟨good, (ht p hp good hnd).trans ?_, fun j => hg p j hp hnd⟩
  have : Fact p.Prime := ⟨hp⟩
  rw [integralTrace, Nat.card_eq_fintype_card, ZMod.card]

#print axioms coefficient_from_prime_divisors
#print axioms coefficients_away_of_exact_level

end BSD
