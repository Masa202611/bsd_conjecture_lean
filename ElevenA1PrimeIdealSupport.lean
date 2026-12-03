module

public import ElevenA1PrimeResidue
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.Localization.NormTrace

/-!
# Prime ideal support of the integral descent numerator

The ideal norm of a maximal ideal supporting the numerator is its prime
characteristic. Maximal ideals of the same norm therefore coincide.
-/

@[expose] public section

namespace BSD.ElevenA1

open scoped nonZeroDivisors

instance : IsPrincipalIdealRing DescentIntegers := descentIntegers_isPrincipalIdealRing

/-- The integral norm equals the rational norm in the chosen cubic field. -/
theorem coe_norm_integerCoordinates (z : DescentIntegers) :
    (Algebra.norm ℤ z : ℚ) = Algebra.norm ℚ (z : DescentField) := by
  let _ : FiniteDimensional ℚ DescentField := Module.Finite.of_basis descentBasis
  let _ : IsLocalization (Algebra.algebraMapSubmonoid DescentIntegers ℤ⁰) DescentField :=
    IsIntegralClosure.isLocalization_of_isSeparable ℤ ℚ DescentField DescentIntegers
  have h := Algebra.norm_localization (R := ℤ) (Rₘ := ℚ) (S := DescentIntegers)
    (Sₘ := DescentField) (nonZeroDivisors ℤ) z
  change Algebra.norm ℚ (z : DescentField) = algebraMap ℤ ℚ (Algebra.norm ℤ z) at h
  simpa only [algebraMap_int_eq, Int.coe_castRingHom] using h.symm

theorem absNorm_eq_prime_characteristic (I : Ideal DescentIntegers) [I.IsMaximal]
    (hI : I ≠ ⊥) {A : ℤ} {d : ℕ} (hcop : Nat.Coprime A.natAbs d)
    (hγ : descentNumerator A d ∈ I) :
    (ringChar (DescentIntegers ⧸ I)).Prime ∧ I.absNorm = ringChar (DescentIntegers ⧸ I) := by
  let _ : Field (DescentIntegers ⧸ I) := Ideal.Quotient.field I
  let _ : Ring.HasFiniteQuotients DescentIntegers :=
    Ring.HasFiniteQuotients.of_module_finite ℤ DescentIntegers
  have := Ring.HasFiniteQuotients.finiteQuotient hI
  let p := ringChar (DescentIntegers ⧸ I)
  have hp : p.Prime := CharP.char_is_prime (DescentIntegers ⧸ I) p
  let _ : Fact p.Prime := ⟨hp⟩
  have hs := prime_residue_surjective (p := p) (Ideal.Quotient.mk I)
    Ideal.Quotient.mk_surjective hcop ((Ideal.Quotient.eq_zero_iff_mem).2 hγ)
  have hb : Function.Bijective (ZMod.castHom (dvd_refl p) (DescentIntegers ⧸ I)) :=
    ⟨(ZMod.castHom (dvd_refl p) (DescentIntegers ⧸ I)).injective, hs⟩
  have hc := Nat.card_congr (Equiv.ofBijective _ hb)
  rw [Nat.card_zmod] at hc
  refine ⟨hp, ?_⟩
  rw [Ideal.absNorm_of_ne_bot hI, Submodule.cardQuot_apply]
  exact hc.symm

/-- At most one maximal ideal of each residue characteristic can support the numerator. -/
theorem eq_of_same_absNorm_of_numerator_mem (I J : Ideal DescentIntegers)
    [I.IsMaximal] [J.IsMaximal] (hI : I ≠ ⊥) (hJ : J ≠ ⊥)
    {A : ℤ} {d : ℕ} (hcop : Nat.Coprime A.natAbs d)
    (hγI : descentNumerator A d ∈ I) (hγJ : descentNumerator A d ∈ J)
    (h : I.absNorm = J.absNorm) : I = J := by
  let _ : Field (DescentIntegers ⧸ I) := Ideal.Quotient.field I
  let _ : Field (DescentIntegers ⧸ J) := Ideal.Quotient.field J
  obtain ⟨hp, hi⟩ := absNorm_eq_prime_characteristic I hI hcop hγI
  obtain ⟨_, hj⟩ := absNorm_eq_prime_characteristic J hJ hcop hγJ
  let p := ringChar (DescentIntegers ⧸ I)
  let _ : Fact p.Prime := ⟨hp⟩
  have hcast : ringChar (DescentIntegers ⧸ J) = p := hj.symm.trans (h.symm.trans hi)
  let _ : CharP (DescentIntegers ⧸ J) p := hcast ▸ ringChar.charP _
  ext z
  simpa only [Ideal.Quotient.eq_zero_iff_mem] using
    same_kernel_of_numerator_reduction (p := p) (Ideal.Quotient.mk I) (Ideal.Quotient.mk J) hcop
      ((Ideal.Quotient.eq_zero_iff_mem).2 hγI) ((Ideal.Quotient.eq_zero_iff_mem).2 hγJ) z

#print axioms coe_norm_integerCoordinates
#print axioms absNorm_eq_prime_characteristic
#print axioms eq_of_same_absNorm_of_numerator_mem

end BSD.ElevenA1
