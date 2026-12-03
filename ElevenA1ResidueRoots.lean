module

public import ElevenA1DescentPolynomial
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# Recovery of the residue of θ from the descent numerator

The coordinate `4θ² - 7θ` is twice `α`, so it has integer coefficients.
It separates roots of the defining cubic in every residue field. The
characteristic 11 calculation handles the failure of division by 121.
-/

@[expose] public section

namespace BSD.ElevenA1

theorem integral_change_of_root {R : Type*} [CommRing R] {t : R}
    (ht : t ^ 3 - 2 * t ^ 2 + 2 = 0) :
    (121 : R) * t = 192 + (4 * t ^ 2 - 7 * t) - 4 * (4 * t ^ 2 - 7 * t) ^ 2 := by
  linear_combination (64 * t - 96) * ht

theorem roots_at_eleven {F : Type*} [Field F] (h11 : (11 : F) = 0) {t : F}
    (ht : t ^ 3 - 2 * t ^ 2 + 2 = 0) : t = 3 ∨ t = 5 := by
  have hprod : (t - 3) * (t - 5) ^ 2 = 0 := by
    linear_combination ht - (t ^ 2 - 5 * t + 7) * h11
  rcases mul_eq_zero.mp hprod with h | h
  · exact Or.inl (sub_eq_zero.mp h)
  · exact Or.inr (sub_eq_zero.mp ((pow_eq_zero_iff (by decide : (2 : ℕ) ≠ 0)).1 h))

theorem root_eq_of_doubled_alpha_eq {F : Type*} [Field F] {s t : F}
    (hs : s ^ 3 - 2 * s ^ 2 + 2 = 0) (ht : t ^ 3 - 2 * t ^ 2 + 2 = 0)
    (he : 4 * s ^ 2 - 7 * s = 4 * t ^ 2 - 7 * t) : s = t := by
  by_cases h11 : (11 : F) = 0
  · have h3 : 4 * (3 : F) ^ 2 - 7 * 3 = 4 := by linear_combination h11
    have h5 : 4 * (5 : F) ^ 2 - 7 * 5 = 10 := by linear_combination 5 * h11
    have hne : (4 : F) ≠ 10 := by
      intro h
      have hz : (1 : F) = 0 := by linear_combination -h11 - 2 * h
      exact one_ne_zero hz
    rcases roots_at_eleven h11 hs with rfl | rfl <;>
      rcases roots_at_eleven h11 ht with rfl | rfl
    · rfl
    · exact (hne (h3.symm.trans (he.trans h5))).elim
    · exact (hne (h3.symm.trans (he.symm.trans h5))).elim
    · rfl
  · have h121 : (121 : F) ≠ 0 := by
      rw [show (121 : F) = (11 : F) ^ 2 by norm_num]
      exact pow_ne_zero _ h11
    apply mul_left_cancel₀ h121
    rw [integral_change_of_root hs, integral_change_of_root ht, he]

/-- At an odd prime supporting the numerator, the cleared denominator is a unit. -/
theorem denominator_ne_zero_of_numerator_reduction {F : Type*} [Field F]
    (h₂ : (2 : F) ≠ 0) {A : ℤ} {d : ℕ} (hcop : Nat.Coprime A.natAbs d) {t : F}
    (hγ : (2 : F) * (A : F) - (d : F) ^ 2 * (4 * t ^ 2 - 7 * t) = 0) : (d : F) ≠ 0 := by
  intro hd
  have ha : (A : F) = 0 := by
    have hmul : (2 : F) * (A : F) = 0 := by simpa only [hd, zero_pow (by decide : (2 : ℕ) ≠ 0),
      zero_mul, sub_zero] using hγ
    exact (mul_eq_zero.mp hmul).resolve_left h₂
  have hInt : IsCoprime A (d : ℤ) := hcop.cast.of_isCoprime_of_dvd_left Int.dvd_natAbs_self
  obtain ⟨a, b, hab⟩ := hInt
  have hF := congrArg (fun z : ℤ => (z : F)) hab
  simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_one, ha, hd, mul_zero, add_zero] at hF
  exact zero_ne_one hF

#print axioms integral_change_of_root
#print axioms roots_at_eleven
#print axioms root_eq_of_doubled_alpha_eq
#print axioms denominator_ne_zero_of_numerator_reduction

end BSD.ElevenA1
