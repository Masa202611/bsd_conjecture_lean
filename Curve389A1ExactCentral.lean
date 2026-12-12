module

public import BSDPrimeHeckeTest
public import ElevenA1ArithmeticInput
public import Curve389A1EulerCentral
import Mathlib.Data.Nat.PadicValNat

/-! The exact-level hypothesis supplies a form with vanishing central value.
This is the form's L-function. No identification at the bad prime is assumed. -/

@[expose] public section
namespace BSD.Curve389A1

open UpperHalfPlane

theorem exact_level {N : ℕ} (hs : Squarefree N)
    (supp : ∀ p : ℕ, p.Prime → (p ∣ N ↔ (p : ℤ) ∣ (model ℤ).Δ)) : N = 389 := by
  have hp : Nat.Prime 389 := prime389
  have he : N.primeFactors = {389} := by
    ext p
    rw [Nat.mem_primeFactors, Finset.mem_singleton]
    constructor
    · rintro ⟨hq, hd, _⟩
      have hi := (supp p hq).mp hd
      rw [discriminant] at hi
      exact (Nat.prime_dvd_prime_iff_eq hq hp).mp (by exact_mod_cast hi)
    · rintro rfl
      exact ⟨hp, (supp _ hp).mpr (by rw [discriminant]; decide), hs.ne_zero⟩
  rw [← Nat.prod_primeFactors_of_squarefree hs, he, Finset.prod_singleton]

theorem two_recurrence {a : ℕ → ℂ} (ha : GoodHecke 389 a) (hz : a 0 = 0)
    (ht : a 2 = -2) (n : ℕ) :
    a (2*n) + (if n % 2 = 0 then 2*a (n/2) else 0) = -2*a n := by
  by_cases hn : n = 0
  · simp [hn, hz]
  let m := n.divMaxPow 2
  generalize hj : padicValNat 2 n = j
  have hm : ¬2 ∣ m := Nat.not_dvd_divMaxPow (by decide) hn
  have hc : Nat.Coprime 2 m := Nat.prime_two.coprime_iff_not_dvd.mpr hm
  have hd : 2^j*m = n := by
    rw [← hj, mul_comm]
    exact Nat.divMaxPow_mul_pow_padicValNat 2 n
  have he (k : ℕ) := ha.2.1 _ _ (hc.pow_left k)
  rw [← hd, ← mul_assoc, ← pow_succ', he (j+1), he j]
  cases j with
  | zero =>
    have hmod : m % 2 ≠ 0 := Nat.dvd_iff_mod_eq_zero.not.mp hm
    simp [hmod, ht, ha.1]
  | succ k =>
    have hmod : (2^k.succ*m) % 2 = 0 := by rw [pow_succ', mul_assoc]; omega
    have hdv : (2^k.succ*m)/2 = 2^k*m := by rw [pow_succ', mul_assoc]; omega
    rw [ite_eq_left hmod, hdv, he k, ha.2.2 2 Nat.prime_two (by decide) k, ht]
    push_cast
    ring

theorem central_of_two (f : CuspForm level389Group 2)
    (ha : GoodHecke 389 (fun n => (qExpansion 1 f).coeff n))
    (ht : (qExpansion 1 f).coeff 2 = -2) :
    ModularForm.L (by decide : (0 : ℤ) < 2) f 1 = 0 := by
  have hw := CongruenceSubgroup.strictWidthInfty_Gamma0 389
  have h1 : (1 : ℝ) ∈ level389Group.strictPeriods := by
    rw [← hw]
    exact level389Group.strictWidthInfty_mem_strictPeriods
  exact cuspL_one_eq_zero_of_hecke_equation f
    (hecke_equation_of_qExpansion_recurrence f hw
      (two_recurrence ha (CuspFormClass.qExpansion_coeff_zero f one_pos h1) ht))

theorem form_central_of_exact_level (h : ExactLevelData (model ℤ)) :
    ∃ f : CuspForm level389Group 2, GoodHecke 389 (fun n => (qExpansion 1 f).coeff n) ∧
      (qExpansion 1 f).coeff 2 = -2 ∧ ModularForm.L (by decide : (0 : ℤ) < 2) f 1 = 0 := by
  obtain ⟨N, hs, supp, f, ho, hm, hg, _, ht⟩ := h
  have he := exact_level hs supp
  subst N
  have ha : GoodHecke 389 (fun n => (qExpansion 1 f).coeff n) := by
    refine ⟨ho, hm, fun p hp hl j => hg p j hp ?_⟩
    intro hd
    exact hl.ne ((Nat.prime_dvd_prime_iff_eq hp prime389).mp hd)
  have ht2 : (qExpansion 1 f).coeff 2 = -2 := by
    have e : (model ℤ).map (Int.castRingHom (ZMod 2)) = model (ZMod 2) := by
      ext <;> simp [model]
    refine (ht 2 Nat.prime_two (by rw [discriminant]; decide) (by decide)).trans ?_
    rw [e, Nat.card_eq_fintype_card, ZMod.card, pointCount_two]
    norm_num
  exact ⟨f, ha, ht2, central_of_two f ha ht2⟩

#print axioms exact_level
#print axioms two_recurrence
#print axioms central_of_two
#print axioms form_central_of_exact_level

end BSD.Curve389A1
