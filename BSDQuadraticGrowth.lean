module

public import BSDTraceDetermination
public import BSDPrimeFricke
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! A coarse bound for rigorous tails. Counting *all* affine pairs
leaves enough room for the second term of the Hecke recurrence. -/

@[expose] public section
namespace BSD
open UpperHalfPlane

theorem trace_norm_le (W : WeierstrassCurve ℤ) {q : ℕ} (hq : q.Prime) :
    ‖traceAt W q‖ ≤ (q : ℝ)^2 - q := by
  classical
  let _ : Fact q.Prime := ⟨hq⟩
  let E := (W.map (Int.castRingHom (ZMod q))).toAffine
  let S := {xy : ZMod q × ZMod q // E.Nonsingular xy.1 xy.2}
  have hcard : Nat.card E.Point = Fintype.card S + 1 := by
    rw [Nat.card_congr E.nonsingularPointEquiv]
    change Nat.card (Option S) = _
    rw [Nat.card_eq_fintype_card, Fintype.card_option]
  have hb : Fintype.card S ≤ q^2 := by
    simpa [Fintype.card_prod, ZMod.card, sq] using
      (Fintype.card_le_of_injective (fun x : S => x.val) Subtype.val_injective)
  have ht : traceAt W q = ((q - (Fintype.card S : ℝ) : ℝ) : ℂ) := by
    unfold traceAt
    change (((Nat.card (ZMod q) : ℤ) + 1 - Nat.card E.Point : ℤ) : ℂ) = _
    rw [hcard, Nat.card_eq_fintype_card, ZMod.card]
    push_cast
    ring
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq.two_le
  have hb' : (Fintype.card S : ℝ) ≤ (q : ℝ)^2 := by exact_mod_cast hb
  rw [ht, Complex.norm_real, Real.norm_eq_abs, abs_le]
  constructor
  · linarith
  · nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card S)]

theorem hecke_quadratic_growth (a : ℕ → ℂ) (ho : a 1 = 1)
    (hm : ∀ m n : ℕ, m.Coprime n → a (m*n) = a m * a n)
    (hb : ∀ q : ℕ, q.Prime → ‖a q‖ ≤ (q : ℝ)^2 - q)
    (hr : ∀ q : ℕ, q.Prime → ∀ j : ℕ, ‖a (q^(j+2))‖ ≤
      ‖a q‖ * ‖a (q^(j+1))‖ + (q : ℝ) * ‖a (q^j)‖) :
    ∀ n : ℕ, n ≠ 0 → ‖a n‖ ≤ (n : ℝ)^2 := by
  have hp (q : ℕ) (hq : q.Prime) (j : ℕ) : ‖a (q^j)‖ ≤ ((q : ℝ)^j)^2 := by
    have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq.two_le
    induction j using Nat.twoStepInduction with
    | zero => simp [ho]
    | one => simpa using (hb q hq).trans (sub_le_self _ (Nat.cast_nonneg _))
    | more j h0 h1 =>
      refine (hr q hq j).trans ((add_le_add
        (mul_le_mul (hb q hq) h1 (norm_nonneg _) ((norm_nonneg _).trans (hb q hq)))
        (mul_le_mul_of_nonneg_left h0 (Nat.cast_nonneg q))).trans ?_)
      have ht := mul_nonneg (mul_nonneg (Nat.cast_nonneg (α := ℝ) q)
        (sq_nonneg ((q : ℝ)^j))) (show 0 ≤ (q : ℝ)^2 - 1 by nlinarith)
      rw [pow_add (q : ℝ) j 2, pow_succ (q : ℝ) j]
      linarith only [ht]
  apply Nat.recOnPosPrimePosCoprime
  · intro q j hq _ _
    simpa using hp q hq j
  · simp
  · simp [ho]
  · intro m n h1 h2 hc h3 h4 _
    rw [hm m n hc, norm_mul, Nat.cast_mul, mul_pow]
    exact mul_le_mul (h3 (by omega)) (h4 (by omega)) (norm_nonneg _) (sq_nonneg _)

theorem prime_form_growth {p : ℕ} [Fact p.Prime] {W : WeierstrassCurve ℤ}
    (f : CuspForm (gammaLevel p) 2) (ht : TraceAgreement W f)
    (ho : (qExpansion 1 f).coeff 1 = 1)
    (hm : ∀ m n : ℕ, m.Coprime n → (qExpansion 1 f).coeff (m*n) =
      (qExpansion 1 f).coeff m * (qExpansion 1 f).coeff n)
    (hg : ∀ q j : ℕ, q.Prime → ¬ q ∣ p → (qExpansion 1 f).coeff (q^(j+2)) =
      (qExpansion 1 f).coeff q * (qExpansion 1 f).coeff (q^(j+1)) -
      (q : ℂ) * (qExpansion 1 f).coeff (q^j))
    (he : ∀ n : ℕ, n ≠ 0 → (qExpansion 1 f).coeff (p*n) =
      (qExpansion 1 f).coeff p * (qExpansion 1 f).coeff n) :
    ∀ n : ℕ, n ≠ 0 → ‖(qExpansion 1 f).coeff n‖ ≤ (n : ℝ)^2 := by
  apply hecke_quadratic_growth _ ho hm
  · intro q hq
    by_cases h : q = p
    · subst q
      have hw : (1 : ℝ) ∈ (gammaLevel p).strictPeriods := by
        rw [← CongruenceSubgroup.strictWidthInfty_Gamma0 p]
        exact (gammaLevel p).strictWidthInfty_mem_strictPeriods
      have hs := prime_eigenvalue_sq f ((qExpansion 1 f).coeff p) ho (by
        intro n
        by_cases hn : n = 0
        · rw [hn, mul_zero, CuspFormClass.qExpansion_coeff_zero f one_pos hw, mul_zero]
        exact he n hn)
      have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hq.two_le
      have hn := congrArg norm hs
      rw [norm_pow, norm_one] at hn
      have hle : ‖(qExpansion 1 f).coeff p‖ ≤ 1 := by
        nlinarith [sq_nonneg (‖(qExpansion 1 f).coeff p‖ - 1)]
      exact hle.trans (by nlinarith)
    rw [ht q hq h]
    exact trace_norm_le W hq
  · intro q hq j
    by_cases h : q = p
    · subst q
      rw [show p^(j+2) = p * p^(j+1) by rw [pow_succ' p (j+1)],
        he _ (pow_ne_zero _ hq.ne_zero), norm_mul]
      exact le_add_of_nonneg_right (by positivity)
    rw [hg q j hq (fun hd => h ((Nat.prime_dvd_prime_iff_eq hq Fact.out).mp hd))]
    exact (norm_sub_le _ _).trans (by simp)

#print axioms trace_norm_le
#print axioms hecke_quadratic_growth
#print axioms prime_form_growth

end BSD
