module

public import Mathlib.Algebra.Squarefree.Basic

/-!
# A factorization with even exponents is a square up to a unit
-/

@[expose] public section

namespace BSD

/-- A nonzero element whose prime multiplicities are all even is associated to a square. -/
theorem exists_associated_square_of_even_multiplicities {M : Type*} [CommMonoidWithZero M]
    [UniqueFactorizationMonoid M] {z : M} (hz : z ≠ 0)
    (h : ∀ p : M, Prime p → Even (multiplicity p z)) : ∃ w : M, Associated (w ^ 2) z := by
  obtain ⟨w, d, rfl, hd⟩ := exists_sq_mul_squarefree z
  refine ⟨w, ?_⟩
  suffices IsUnit d from associated_mul_unit_right _ _ this
  by_contra hdu
  obtain ⟨p, hp, hpd⟩ := WfDvdMonoid.exists_irreducible_factor hdu (right_ne_zero_of_mul hz)
  have hpd₁ : multiplicity p d = 1 := by
    apply multiplicity_eq_of_dvd_of_not_dvd (k := 1) (by simpa using hpd)
    intro hps
    exact hp.not_isUnit (hd p (by simpa [pow_two] using hps))
  have hp' := UniqueFactorizationMonoid.irreducible_iff_prime.mp hp
  have he := h p hp'
  rw [multiplicity_mul hp' (FiniteMultiplicity.of_prime_left hp' hz), hpd₁,
    multiplicity_pow hp'] at he
  obtain ⟨k, hk⟩ := he
  omega

#print axioms exists_associated_square_of_even_multiplicities

end BSD
