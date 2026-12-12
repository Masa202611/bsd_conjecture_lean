module

public import BSDPrimeParity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! From a real trace above the fixed point to a real Mellin kernel. -/

@[expose] public section
namespace BSD

open UpperHalfPlane ModularGroup Complex Set MeasureTheory

variable {p : ℕ} [Fact p.Prime] (f : CuspForm (gammaLevel p) 2)

noncomputable def primeAxis (t : ℝ) : ℂ := f (ofComplex (I * t))

theorem primeAxis_inversion (c : ℂ)
    (he : ∀ n : ℕ, n ≠ 0 → (qExpansion 1 f).coeff (p*n) = c * (qExpansion 1 f).coeff n)
    {t : ℝ} (ht : 0 < t) :
    primeAxis f (1 / (p*t)) = c * ((p : ℂ)*(t : ℂ)^2) * primeAxis f t := by
  have hp : 0 < (p : ℝ) := Nat.cast_pos.mpr (NeZero.pos p)
  have hw : (1 : ℝ) ∈ (gammaLevel p).strictPeriods := by
    rw [← CongruenceSubgroup.strictWidthInfty_Gamma0 p]
    exact (gammaLevel p).strictWidthInfty_mem_strictPeriods
  have h := primeFricke_eigen f c (by
    intro n
    by_cases hn : n = 0
    · rw [hn, mul_zero, CuspFormClass.qExpansion_coeff_zero f one_pos hw, mul_zero]
    exact he n hn) (ofComplex (I * t))
  have h1 : 0 < (I * (t : ℂ)).im := by simpa
  have h2 : 0 < (I * (↑(1 / (p*t)) : ℂ)).im := by simpa using one_div_pos.mpr (mul_pos hp ht)
  have hi : S • dilate p (ofComplex (I * t)) = ofComplex (I * (↑(1 / (p*t)) : ℂ)) := by
    apply UpperHalfPlane.ext
    rw [modular_S_smul]
    simp only [dilate, ofComplex_apply_of_im_pos h1, ofComplex_apply_of_im_pos h2]
    push_cast
    rw [inv_neg, mul_inv_rev, mul_inv_rev, inv_I]
    ring
  rw [primeFricke_apply, hi, div_eq_iff (mul_ne_zero (by exact_mod_cast NeZero.ne p)
    (pow_ne_zero _ (UpperHalfPlane.ne_zero _)))] at h
  unfold primeAxis
  rw [h, ofComplex_apply_of_im_pos h1]
  simp only [mul_pow, I_sq]
  ring

theorem primeAxis_real_kernel {c : ℂ} {b : ℝ} (hb : 0 < b) (fix : 1/(p*b) = b)
    (he : ∀ n : ℕ, n ≠ 0 → (qExpansion 1 f).coeff (p*n) = c * (qExpansion 1 f).coeff n)
    (hne : primeAxis f b ≠ 0)
    (hr : ∀ t : ℝ, b ≤ t → ((primeAxis f t).re : ℂ) = primeAxis f t) :
    c = 1 ∧
    (∀ t : ℝ, 0 < t → (primeAxis f (1/(p*t))).re = (p*t^2)*(primeAxis f t).re) ∧
    ModularForm.Λ (by decide : (0 : ℤ) < 2) f = mellin (fun t => ((primeAxis f t).re : ℂ)) := by
  have hp : 0 < (p : ℝ) := Nat.cast_pos.mpr (NeZero.pos p)
  have hc : c = 1 := by
    have h := primeAxis_inversion f c he hb
    have hu := (div_eq_iff (mul_pos hp hb).ne').mp fix
    have hs : (p : ℂ) * (b : ℂ)^2 = 1 := by
      exact_mod_cast (show (p : ℝ) * b^2 = 1 by nlinarith)
    rw [fix, hs, mul_one] at h
    exact mul_right_cancel₀ hne (h.symm.trans (one_mul _).symm)
  have hinv (t : ℝ) (ht : 0 < t) :
      primeAxis f (1/(p*t)) = ((p*t^2 : ℝ) : ℂ) * primeAxis f t := by
    rw [primeAxis_inversion f c he ht, hc, one_mul]
    push_cast
    rfl
  refine ⟨hc, ?_, ?_⟩
  · intro t ht
    rw [hinv t ht, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
  · rw [CuspForm.Λ_eq_mellin]
    funext s
    unfold mellin
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    change 0 < t at ht
    apply congrArg (fun a : ℂ => (t : ℂ) ^ (s - 1) • a)
    change primeAxis f t = ((primeAxis f t).re : ℂ)
    by_cases h : b ≤ t
    · exact (hr t h).symm
    have hi : b ≤ 1 / (p*t) := fix.symm.le.trans
      (one_div_le_one_div_of_le (mul_pos hp ht)
        (mul_le_mul_of_nonneg_left (le_of_not_ge h) hp.le))
    have hh := hr _ hi
    rw [hinv t ht, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, ofReal_mul] at hh
    exact mul_left_cancel₀ (ofReal_ne_zero.mpr (mul_pos hp (pow_pos ht 2)).ne') hh.symm

#print axioms primeAxis_inversion
#print axioms primeAxis_real_kernel

end BSD
