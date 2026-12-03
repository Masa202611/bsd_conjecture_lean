module

public import ElevenA1DescentNumerator
public import ElevenA1ResidueRoots
import Mathlib.Tactic.NormNum

/-!
# The numerator selects at most one prime over each rational prime

Every residue map killing the numerator sends θ into the prime subfield.
The image of θ there is uniquely determined, so two such maps of the same
characteristic have the same kernel.
-/

@[expose] public section

namespace BSD.ElevenA1

private theorem zero_of_cubic_at_two {F : Type*} [Field F] (h₂ : (2 : F) = 0) {t : F}
    (ht : t ^ 3 - 2 * t ^ 2 + 2 = 0) : t = 0 := by
  apply (pow_eq_zero_iff (by decide : (3 : ℕ) ≠ 0)).1
  simpa only [h₂, zero_mul, sub_zero, add_zero] using ht

private theorem map_integerTheta_cubic {F : Type*} [Field F] (f : DescentIntegers →+* F) :
    f integerTheta ^ 3 - 2 * f integerTheta ^ 2 + 2 = 0 := by
  simpa only [map_sub, map_add, map_mul, map_pow, map_ofNat, map_zero] using
    congrArg (fun z : DescentIntegers => f z) integerTheta_relation

variable {p : ℕ} [Fact p.Prime]

/-- The residue of θ lies in the prime subfield of any field that kills the numerator. -/
theorem exists_prime_residue_of_theta {F : Type*} [Field F] [CharP F p]
    (f : DescentIntegers →+* F) {A : ℤ} {d : ℕ} (hcop : Nat.Coprime A.natAbs d)
    (hγ : f (descentNumerator A d) = 0) :
    ∃ t : ZMod p, ZMod.castHom (dvd_refl p) F t = f integerTheta := by
  let i : ZMod p →+* F := ZMod.castHom (dvd_refl p) F
  let z := f integerTheta
  have hz : z ^ 3 - 2 * z ^ 2 + 2 = 0 := map_integerTheta_cubic f
  by_cases h₂ : (2 : F) = 0
  · exact ⟨0, (map_zero i).trans (zero_of_cubic_at_two h₂ hz).symm⟩
  by_cases h11 : (11 : F) = 0
  · rcases roots_at_eleven h11 hz with h | h
    · exact ⟨3, (map_ofNat i 3).trans h.symm⟩
    · exact ⟨5, (map_ofNat i 5).trans h.symm⟩
  rw [map_descentNumerator] at hγ
  have hd := denominator_ne_zero_of_numerator_reduction h₂ hcop hγ
  let b : ZMod p := 2 * (A : ZMod p) / (d : ZMod p) ^ 2
  have hb : i b = 4 * z ^ 2 - 7 * z := by
    simp only [b, map_div₀, map_pow, map_mul, map_ofNat, map_intCast, map_natCast]
    apply (div_eq_iff (pow_ne_zero 2 hd)).2
    exact (sub_eq_zero.mp hγ).trans (mul_comm _ _)
  have h121 : (121 : F) ≠ 0 := by
    rw [show (121 : F) = (11 : F) ^ 2 by norm_num]
    exact pow_ne_zero _ h11
  refine ⟨(192 + b - 4 * b ^ 2) / 121, ?_⟩
  change i ((192 + b - 4 * b ^ 2) / 121) = z
  simp only [map_div₀, map_sub, map_add, map_mul, map_pow, map_ofNat, hb]
  apply (div_eq_iff h121).2
  exact (integral_change_of_root hz).symm.trans (mul_comm _ _)

/-- A surjective residue map whose kernel contains the numerator has residue degree one. -/
theorem prime_residue_surjective {F : Type*} [Field F] [CharP F p]
    (f : DescentIntegers →+* F) (hf : Function.Surjective f)
    {A : ℤ} {d : ℕ} (hcop : Nat.Coprime A.natAbs d) (hγ : f (descentNumerator A d) = 0) :
    Function.Surjective (ZMod.castHom (dvd_refl p) F) := by
  obtain ⟨t, ht⟩ := exists_prime_residue_of_theta f hcop hγ
  intro y
  obtain ⟨z, rfl⟩ := hf y
  obtain ⟨a, b, c, rfl⟩ := exists_integerCoordinates z
  refine ⟨(a : ZMod p) + (b : ZMod p) * t + (c : ZMod p) * t ^ 2, ?_⟩
  simp only [map_add, map_mul, map_pow, map_intCast, ht, map_integerCoordinates]

private theorem prime_residue_unique {A : ℤ} {d : ℕ} (hcop : Nat.Coprime A.natAbs d)
    {s t : ZMod p} (hs : s ^ 3 - 2 * s ^ 2 + 2 = 0) (ht : t ^ 3 - 2 * t ^ 2 + 2 = 0)
    (h₁ : 2 * (A : ZMod p) - (d : ZMod p) ^ 2 * (4 * s ^ 2 - 7 * s) = 0)
    (h₂ : 2 * (A : ZMod p) - (d : ZMod p) ^ 2 * (4 * t ^ 2 - 7 * t) = 0) : s = t := by
  by_cases htwo : (2 : ZMod p) = 0
  · exact (zero_of_cubic_at_two htwo hs).trans (zero_of_cubic_at_two htwo ht).symm
  have hd := denominator_ne_zero_of_numerator_reduction htwo hcop h₁
  apply root_eq_of_doubled_alpha_eq hs ht
  apply mul_left_cancel₀ (pow_ne_zero 2 hd)
  exact (sub_eq_zero.mp h₁).symm.trans (sub_eq_zero.mp h₂)

private theorem conditions_of_prime_residue {F : Type*} [Field F] [CharP F p]
    (f : DescentIntegers →+* F) {A : ℤ} {d : ℕ} (hγ : f (descentNumerator A d) = 0)
    {t : ZMod p} (ht : ZMod.castHom (dvd_refl p) F t = f integerTheta) :
    t ^ 3 - 2 * t ^ 2 + 2 = 0 ∧
      2 * (A : ZMod p) - (d : ZMod p) ^ 2 * (4 * t ^ 2 - 7 * t) = 0 := by
  rw [map_descentNumerator] at hγ
  constructor <;> apply (ZMod.castHom (dvd_refl p) F).injective
  · simpa only [map_sub, map_add, map_mul, map_pow, map_ofNat, map_zero, ht] using
      map_integerTheta_cubic f
  · simpa only [map_sub, map_mul, map_pow, map_ofNat, map_intCast, map_natCast,
      map_zero, ht] using hγ

/-- Two residue maps of the same characteristic killing the numerator have equal kernels. -/
theorem same_kernel_of_numerator_reduction {F G : Type*} [Field F] [Field G]
    [CharP F p] [CharP G p] (f : DescentIntegers →+* F) (g : DescentIntegers →+* G)
    {A : ℤ} {d : ℕ} (hcop : Nat.Coprime A.natAbs d)
    (hf : f (descentNumerator A d) = 0) (hg : g (descentNumerator A d) = 0)
    (z : DescentIntegers) : f z = 0 ↔ g z = 0 := by
  obtain ⟨s, hs⟩ := exists_prime_residue_of_theta f hcop hf
  obtain ⟨t, ht⟩ := exists_prime_residue_of_theta g hcop hg
  obtain ⟨hs₁, hs₂⟩ := conditions_of_prime_residue f hf hs
  obtain ⟨ht₁, ht₂⟩ := conditions_of_prime_residue g hg ht
  have hst := prime_residue_unique hcop hs₁ ht₁ hs₂ ht₂
  subst t
  obtain ⟨a, b, c, rfl⟩ := exists_integerCoordinates z
  let r : ZMod p := (a : ZMod p) + (b : ZMod p) * s + (c : ZMod p) * s ^ 2
  have hF : ZMod.castHom (dvd_refl p) F r = f (integerCoordinates a b c) := by
    simp only [r, map_add, map_mul, map_pow, map_intCast, hs, map_integerCoordinates]
  have hG : ZMod.castHom (dvd_refl p) G r = g (integerCoordinates a b c) := by
    simp only [r, map_add, map_mul, map_pow, map_intCast, ht, map_integerCoordinates]
  rw [← hF, ← hG, map_eq_zero_iff _ (ZMod.castHom (dvd_refl p) F).injective,
    map_eq_zero_iff _ (ZMod.castHom (dvd_refl p) G).injective]

#print axioms exists_prime_residue_of_theta
#print axioms prime_residue_surjective
#print axioms same_kernel_of_numerator_reduction

end BSD.ElevenA1
