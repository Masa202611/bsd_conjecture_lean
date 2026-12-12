module

public import BSDQuadraticEuler
public import ElevenA1ActualEuler
public import ElevenA1GoodEuler

/-! Reducing the coefficient comparison for `11a1` to Hecke relations at primes. -/

@[expose] public section

namespace BSD.ElevenA1

open WeierstrassCurve

/-- A normalized, multiplicative complex sequence matches the actual curve's
Dirichlet coefficients if its good-prime values are the point traces and its
prime-power coefficients satisfy the indicated good and bad Hecke relations. -/
theorem coefficients_eq_actual_of_hecke_relations (a : ℕ → ℂ)
    (hOne : a 1 = 1)
    (hMul : ∀ m n : ℕ, m.Coprime n → a (m * n) = a m * a n)
    (hPrime : ∀ (p : ℕ) [NeZero p], GoodPrime p → a p = (pointTrace p : ℂ))
    (hGood : ∀ (p : ℕ), GoodPrime p → ∀ j : ℕ,
      a (p ^ (j + 2)) = a p * a (p ^ (j + 1)) - (p : ℂ) * a (p ^ j))
    (hEleven : a 11 = 1)
    (hBad : ∀ j : ℕ, a (11 ^ (j + 2)) = a 11 * a (11 ^ (j + 1))) :
    ∀ n : ℕ, n ≠ 0 → a n = ((model ℚ).LFunction n : ℂ) := by
  let b : ℕ → ℂ := fun n => ((model ℚ).LFunction n : ℂ)
  have hCurve := (model ℚ).LFunction_isMultiplicative
  have hbOne : b 1 = 1 := by simp [b, hCurve.map_one]
  have hbMul (m n : ℕ) (h : m.Coprime n) : b (m * n) = b m * b n := by
    simp [b, hCurve.map_mul_of_coprime h]
  have hPow (p : ℕ) (hp : p.Prime) : ∀ j : ℕ, a (p ^ j) = b (p ^ j) := by
    by_cases hp11 : p = 11
    · subst p
      have hb (j : ℕ) : b (11 ^ j) = 1 := by
        simp [b, actualLFunction_apply_eleven_pow]
      intro j
      induction j using Nat.twoStepInduction with
      | zero => simp only [pow_zero, hOne, hbOne]
      | one => rw [hb 1, pow_one, hEleven]
      | more j _ ih => rw [hBad j, hEleven, one_mul, ih, hb (j + 1), hb (j + 2)]
    · let : NeZero p := ⟨hp.ne_zero⟩
      have hg := (goodPrime_iff_ne_eleven hp).mpr hp11
      let P := PowerSeries.invOfUnit (goodLocalPolynomial p hg).toPowerSeries 1
      have hb (j : ℕ) : b (p ^ j) = (↑(PowerSeries.coeff (R := ℤ) j P) : ℂ) :=
        congrArg (fun z : ℤ => (z : ℂ)) (actualLFunction_apply_goodPrime_pow hg j)
      obtain ⟨_, h1, hrec⟩ := quadraticEuler_coefficients (pointTrace p) (p : ℤ)
      have hP : P = PowerSeries.invOfUnit (1 - PowerSeries.C (pointTrace p) * PowerSeries.X +
          PowerSeries.C (p : ℤ) * PowerSeries.X ^ 2) 1 := by
        simp only [P, goodLocalPolynomial, Polynomial.coe_add, Polynomial.coe_sub,
          Polynomial.coe_one, Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_X,
          Polynomial.coe_pow]
      intro j
      induction j using Nat.twoStepInduction with
      | zero => simp only [pow_zero, hOne, hbOne]
      | one =>
          rw [hb 1, hP, h1, pow_one]
          exact hPrime p hg
      | more j ih₀ ih₁ =>
          rw [hGood p hg, hPrime p hg, ih₀, ih₁, hb j, hb (j + 1), hb (j + 2)]
          rw [hP, hrec j]
          simp
  intro n hn
  change a n = b n
  rw [Nat.multiplicative_factorization a hMul hOne hn,
    Nat.multiplicative_factorization b hbMul hbOne hn]
  exact Finsupp.prod_congr (fun p hp => hPow p (Nat.prime_of_mem_primeFactors hp) _)

#print axioms coefficients_eq_actual_of_hecke_relations

end BSD.ElevenA1
