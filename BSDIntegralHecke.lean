module

public import Curve501029A1Order
import BSDDeletePrime
import BSDPrimeFricke
import Mathlib.Tactic.NormNum

/-! All coefficients, including the unobserved part of the expansion, are
integral for the prime-level form selected by trace agreement. -/

@[expose] public section
namespace BSD
open UpperHalfPlane

theorem integral_hecke {N : ℕ} (a : ℕ → ℂ) (hz : a 0 = 0) (ho : a 1 = 1)
    (hm : ∀ m n : ℕ, m.Coprime n → a (m*n) = a m * a n)
    (hp : ∀ p : ℕ, p.Prime → ∃ z : ℤ, a p = z)
    (hg : ∀ p j : ℕ, p.Prime → ¬ p ∣ N → a (p^(j+2)) =
      a p * a (p^(j+1)) - (p : ℂ) * a (p^j))
    (hb : ∀ p j : ℕ, p.Prime → p ∣ N → a (p^(j+2)) = a p * a (p^(j+1))) :
    ∀ n : ℕ, ∃ z : ℤ, a n = z := by
  apply Nat.recOnPosPrimePosCoprime
  · intro p j hpr hj
    clear hj
    obtain ⟨z,hz'⟩ := hp p hpr
    induction j using Nat.twoStepInduction with
    | zero => exact ⟨1, by simp [ho]⟩
    | one => exact ⟨z, by simpa using hz'⟩
    | more j h0 h1 =>
      obtain ⟨u,hu⟩ := h0
      obtain ⟨v,hv⟩ := h1
      by_cases hd : p ∣ N
      · exact ⟨z*v, by rw [hb p j hpr hd, hz', hv, Int.cast_mul]⟩
      · exact ⟨z*v-p*u, by rw [hg p j hpr hd, hz', hv, hu]; simp⟩
  · exact ⟨0, by simp [hz]⟩
  · exact ⟨1, by simp [ho]⟩
  · rintro m n _ _ hc ⟨u,hu⟩ ⟨v,hv⟩
    exact ⟨u*v, by rw [hm m n hc, hu, hv, Int.cast_mul]⟩

theorem trace_form_integral {p : ℕ} [Fact p.Prime] (hl : 6 ≤ p)
    {W : WeierstrassCurve ℤ}
    (level : ∀ {N : ℕ}, Squarefree N →
      (∀ q : ℕ, q.Prime → (q ∣ N ↔ (q : ℤ) ∣ W.Δ)) → N = p)
    (h : ExactLevelData W) (f : CuspForm (gammaLevel p) 2)
    (hf : GoodHecke p (fun n => (qExpansion 1 f).coeff n))
    (tf : TraceAgreement W f) :
    ∀ n : ℕ, ∃ z : ℤ, (qExpansion 1 f).coeff n = z := by
  obtain ⟨N, hs, supp, g, ho, hm, hg, bad, ht⟩ := h
  have he := level hs supp
  subst N
  have hn (q : ℕ) (hq : q.Prime) (hne : q ≠ p) : ¬ q ∣ p :=
    fun hd => hne ((Nat.prime_dvd_prime_iff_eq hq (Fact.out : p.Prime)).mp hd)
  have tr : TraceAgreement W g := fun q hq hne =>
    ht q hq (fun hd => hn q hq hne ((supp q hq).mpr hd)) (hn q hq hne)
  have hh : GoodHecke p (fun n => (qExpansion 1 g).coeff n) :=
    ⟨ho, hm, fun q hq hlt j => hg q j hq (hn q hq hlt.ne)⟩
  have same := trace_determination hl hf hh tf (fun q hq _ => tr q hq (by omega))
  subst f
  let a := fun n => (qExpansion 1 g).coeff n
  have hw : (1 : ℝ) ∈ (gammaLevel p).strictPeriods := by
    rw [← CongruenceSubgroup.strictWidthInfty_Gamma0 p]
    exact (gammaLevel p).strictWidthInfty_mem_strictPeriods
  have hz : a 0 = 0 := CuspFormClass.qExpansion_coeff_zero g one_pos hw
  have hpow (j : ℕ) : a (p^(j+1)) = a p * a (p^j) := by
    cases j with
    | zero => rw [pow_zero, pow_one, show a 1 = 1 from ho, mul_one]
    | succ j => exact bad p j (Fact.out : p.Prime) dvd_rfl
  have hmul := mul_prime_of_powers (a := a) (Fact.out : p.Prime) hm hpow
  have hsq := prime_eigenvalue_sq g (a p) ho (by
    intro n
    by_cases h0 : n = 0
    · change a (p*n) = a p * a n
      rw [h0, mul_zero, hz, mul_zero]
    exact hmul n h0)
  refine integral_hecke a hz ho hm ?_ hg bad
  intro q hq
  by_cases he : q = p
  · subst q
    rcases sq_eq_one_iff.mp hsq with h1 | h1
    · exact ⟨1, by simpa using h1⟩
    · exact ⟨-1, by simpa using h1⟩
  · unfold a
    rw [tr q hq he]
    exact ⟨(Nat.card (ZMod q) : ℤ) + 1 -
      (Nat.card (W.map (Int.castRingHom (ZMod q))).toAffine.Point : ℤ), rfl⟩

#print axioms integral_hecke
#print axioms trace_form_integral
end BSD
