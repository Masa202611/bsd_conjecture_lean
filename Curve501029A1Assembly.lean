module

public import BSDIntegralHecke
public import BSDSeriesAssembly
public import BSDHornerEnvelope
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Discharge the real series hypothesis for the same normalized eigenform.
The exact-level witness and finite coefficient comparisons remain inputs. -/

@[expose] public section
namespace BSD
open UpperHalfPlane Horner Set

theorem normalized_axis {p : ℕ} [Fact p.Prime] (f : CuspForm (gammaLevel p) 2)
    (a : ℕ → ℤ) (ha : ∀ n, (qExpansion 1 f).coeff n = (a n : ℂ))
    {t : ℝ} (ht : 0 < t) {x y : ℝ} (hx : x = Real.exp (-(2*Real.pi*t)))
    (hs : HasSum (fun j : ℕ => (a (j+1) : ℝ) * x^j) y) :
    primeAxis f t = ((x*y : ℝ) : ℂ) := by
  have hw : (1 : ℝ) ∈ (gammaLevel p).strictPeriods := by
    rw [← CongruenceSubgroup.strictWidthInfty_Gamma0 p]
    exact (gammaLevel p).strictWidthInfty_mem_strictPeriods
  let z := ofComplex (Complex.I * (t : ℂ))
  have he : (z : ℂ) = Complex.I * t := by
    rw [show z = ofComplex (Complex.I * t) from rfl, ofComplex_apply_of_im_pos]
    simpa using ht
  have hq : Function.Periodic.qParam 1 (z : ℂ) = (x : ℂ) := by
    rw [he, hx, Complex.ofReal_exp]
    simp only [Function.Periodic.qParam, Complex.ofReal_neg, Complex.ofReal_mul,
      Complex.ofReal_ofNat, Complex.ofReal_one, div_one]
    congr 1
    linear_combination (2 * (Real.pi : ℂ) * t) * Complex.I_sq
  have hf := ModularForm.hasSum_qExpansion (Γ := gammaLevel p) f one_pos hw z
  have h := (hasSum_nat_add_iff' 1).mpr hf
  simp only [Finset.sum_range_one, CuspFormClass.qExpansion_coeff_zero f one_pos hw,
    zero_mul, sub_zero, hq] at h
  rw [Complex.ofReal_mul]
  refine h.unique ?_
  refine ((Complex.hasSum_ofReal.mpr hs).mul_left (x : ℂ)).congr_fun fun j => ?_
  rw [ha, pow_succ]
  push_cast
  ring

namespace Curve501029A1

theorem series_of_coefficients (f : Form) (a : ℕ → ℤ)
    (ha : ∀ n, (qExpansion 1 f).coeff n = (a n : ℂ))
    (hg : ∀ n : ℕ, n ≠ 0 → ‖(qExpansion 1 f).coeff n‖ ≤ (n : ℝ)^2) :
    ∃ Q, Series f (fun x => value x (prefixList a 5000)) Q := by
  let _ : Fact (Nat.Prime 501029) := ⟨prime501029⟩
  have htail (j : ℕ) : tail f j = (a (j+5001) : ℝ) := by simp [tail, ha]
  have hb (j : ℕ) : |tail f j| ≤ ((j : ℝ)+5001)^2 := by
    unfold tail
    exact (Complex.abs_re_le_norm _).trans (by simpa using hg (j+5001) (by omega))
  obtain ⟨Q,hc,hs,hv,hd⟩ := normalized_series a (tail f) htail hb
  refine ⟨Q, ?_, hc, hv, hd⟩
  intro t ht
  have ht' : height ≤ t := ht
  have hx : Real.exp (-(2*Real.pi*t)) ≤ 992/1000 := by
    apply le_trans _ height_bounds.2.2.2
    exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left ht'
      (mul_nonneg (by norm_num) Real.pi_pos.le)))
  exact normalized_axis f a ha (height_bounds.1.trans_le ht') rfl
    (hs _ ⟨(Real.exp_pos _).le,hx⟩)

theorem finite_reduction (h : ExactLevelData (model ℤ)) :
    ∃ (f : Form) (a : ℕ → ℤ), GoodHecke 501029 (fun n => (qExpansion 1 f).coeff n) ∧
      TraceAgreement (model ℤ) f ∧
      (∀ n, (qExpansion 1 f).coeff n = (a n : ℂ)) ∧
      (∃ Q, Series f (fun x => value x (prefixList a 5000)) Q) ∧
      ∀ lo neg : List ℤ, Scores lo neg →
        List.Forall₂ (· ≤ ·) lo (prefixList a 5000) →
        List.Forall₂ (· ≤ ·) neg (opposite (prefixList a 5000)) →
        let L := ModularForm.L (by decide : (0 : ℤ) < 2) f
        analyticOrderAt L 1 ≤ 4 ∧
        (analyticOrderAt L 1 = 4 ↔ L 1 = 0 ∧ iteratedDeriv 2 L 1 = 0) := by
  let _ : Fact (Nat.Prime 501029) := ⟨prime501029⟩
  obtain ⟨f,hf,tf,hs⟩ := envelope_reduction h
  obtain ⟨g,hg,tg,hbound,_⟩ := reduction h
  have same := trace_determination (by decide : 6 ≤ 501029) hf hg tf (fun q hq _ => tg q hq (by omega))
  subst g
  choose a ha using trace_form_integral (by decide : 6 ≤ 501029) exact_level h f hf tf
  obtain ⟨Q,hq⟩ := series_of_coefficients f a ha hbound
  exact ⟨f,a,hf,tf,ha,⟨Q,hq⟩,fun lo neg => hs lo neg _ Q hq⟩

#print axioms BSD.normalized_axis
#print axioms series_of_coefficients
#print axioms finite_reduction
end Curve501029A1
end BSD
