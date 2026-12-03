module

public import ElevenA1PrimeIdealSupport
import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# Norms of the prime factors of a descent numerator

The principal ideal of each irreducible factor has prime absolute norm.
Factors whose principal ideals have the same norm are associated.
-/

@[expose] public section

namespace BSD.ElevenA1

private theorem span_factor_ne_bot {r : DescentIntegers} (hr : r ≠ 0) :
    Ideal.span ({r} : Set DescentIntegers) ≠ ⊥ := by
  intro he
  have h := Ideal.mem_span_singleton_self r
  rw [he] at h
  exact hr (Ideal.mem_bot.1 h)

theorem prime_abs_norm_of_factor {A : ℤ} {d : ℕ} (hcop : Nat.Coprime A.natAbs d)
    {r : DescentIntegers} (hr : Irreducible r) (hd : r ∣ descentNumerator A d) :
    (Ideal.span ({r} : Set DescentIntegers)).absNorm.Prime := by
  let I := Ideal.span ({r} : Set DescentIntegers)
  let _ : I.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hr
  have hm : descentNumerator A d ∈ I := Ideal.mem_span_singleton.2 hd
  obtain ⟨hp, he⟩ := absNorm_eq_prime_characteristic I (span_factor_ne_bot hr.ne_zero) hcop hm
  rw [← he] at hp
  exact hp

theorem associated_of_factors_eq_abs_norm {A : ℤ} {d : ℕ} (hcop : Nat.Coprime A.natAbs d)
    {r s : DescentIntegers} (hr : Irreducible r) (hs : Irreducible s)
    (h₁ : r ∣ descentNumerator A d) (h₂ : s ∣ descentNumerator A d)
    (he : (Ideal.span ({r} : Set DescentIntegers)).absNorm =
      (Ideal.span ({s} : Set DescentIntegers)).absNorm) : Associated r s := by
  let I := Ideal.span ({r} : Set DescentIntegers)
  let J := Ideal.span ({s} : Set DescentIntegers)
  let _ : I.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hr
  let _ : J.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hs
  apply Ideal.span_singleton_eq_span_singleton.1
  exact eq_of_same_absNorm_of_numerator_mem I J (span_factor_ne_bot hr.ne_zero)
    (span_factor_ne_bot hs.ne_zero) hcop (Ideal.mem_span_singleton.2 h₁) (Ideal.mem_span_singleton.2 h₂) he

#print axioms prime_abs_norm_of_factor
#print axioms associated_of_factors_eq_abs_norm

end BSD.ElevenA1
