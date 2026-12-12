module

public import ElevenA1Local
public import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic.NormNum

/-! The level forced by an exact-conductor witness for `11a1`. -/

@[expose] public section

namespace BSD.ElevenA1

/-- A squarefree exact-conductor witness for the integral model has level 11. -/
theorem exactConductorLevel_eq_eleven {N : ℕ} (hN : Squarefree N)
    (hSupport : ∀ p : ℕ, p.Prime → (p ∣ N ↔ (p : ℤ) ∣ (model ℤ).Δ)) : N = 11 := by
  have hPrime : Nat.Prime 11 := by decide
  have hFactors : N.primeFactors = {11} := by
    ext p
    rw [Nat.mem_primeFactors, Finset.mem_singleton]
    constructor
    · rintro ⟨hp, hDvd, _⟩
      have hInt := (hSupport p hp).mp hDvd
      rw [discriminant, dvd_neg] at hInt
      have hNat : p ∣ (11 : ℕ) ^ 5 := by exact_mod_cast hInt
      exact (Nat.prime_dvd_prime_iff_eq hp hPrime).mp (hp.dvd_of_dvd_pow hNat)
    · rintro rfl
      refine ⟨hPrime, (hSupport 11 hPrime).mpr ?_, hN.ne_zero⟩
      rw [discriminant]
      decide
  rw [← Nat.prod_primeFactors_of_squarefree hN, hFactors, Finset.prod_singleton]

#print axioms exactConductorLevel_eq_eleven

end BSD.ElevenA1
