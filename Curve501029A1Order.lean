module

public import BSDPrimeAxis
public import BSDQuadraticGrowth
public import BSDTwoWindowOrder
public import Curve501029A1Traces
import BSDDeletePrime
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! A conditional order test at level 501029. The interval certificate,
the exact-level witness and central vanishing remain separate inputs. -/

@[expose] public section
namespace BSD

open UpperHalfPlane Complex Set

/-- Parity applies directly to L even when the completion carries a scale factor. -/
theorem prime_order_two_or_four {p : ℕ} [Fact p.Prime] (f : CuspForm (gammaLevel p) 2)
    (he : ∀ n : ℕ, n ≠ 0 → (qExpansion 1 f).coeff (p*n) = (qExpansion 1 f).coeff n)
    (hu : analyticOrderAt (ModularForm.L (by decide : (0 : ℤ) < 2) f) 1 ≤ 4)
    (hz : ModularForm.L (by decide : (0 : ℤ) < 2) f 1 = 0) :
    let L := ModularForm.L (by decide : (0 : ℤ) < 2) f
    (analyticOrderAt L 1 = 4 ∧ iteratedDeriv 2 L 1 = 0) ∨
    (analyticOrderAt L 1 = 2 ∧ iteratedDeriv 2 L 1 ≠ 0) := by
  let L := ModularForm.L (by decide : (0 : ℤ) < 2) f
  have ha : AnalyticAt ℂ L 1 := (CuspForm.differentiable_L _ f).analyticAt 1
  have hp := pos_of_ne_zero (ha.analyticOrderAt_ne_zero.mpr hz)
  let n := (analyticOrderAt L 1).toNat
  have hn : analyticOrderAt L 1 = (n : ℕ∞) :=
    (ENat.natCast_toNat (ne_top_of_le_ne_top (by simp) hu)).symm
  have hs := prime_order_sign f 1 (by simpa using he) hn
  change analyticOrderAt L 1 ≤ 4 at hu
  rw [hn] at hu hp
  have h0 : 0 < n := by exact_mod_cast hp
  have h4 : n ≤ 4 := by exact_mod_cast hu
  rcases (show n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 by omega) with h|h|h|h
  · norm_num [h] at hs
  · rw [h] at hn
    exact Or.inr ⟨by simpa using hn,
      ((analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero ha).mp hn).2⟩
  · norm_num [h] at hs
  · rw [h] at hn
    exact Or.inl ⟨by simpa using hn,
      (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero ha).mp hn.ge 2 (by decide)⟩

namespace Curve501029A1

noncomputable def height : ℝ := 1 / Real.sqrt 501029

theorem height_bounds : 0 < height ∧ 1 / (501029 * height) = height ∧
    95/100 < Real.exp (-(2 * Real.pi * height)) ∧
    Real.exp (-(2 * Real.pi * height)) ≤ 992/1000 := by
  have hlo : (707 : ℝ) < Real.sqrt 501029 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hhi : Real.sqrt 501029 < (708 : ℝ) := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hp : 0 < Real.sqrt (501029 : ℝ) := lt_trans (by norm_num) hlo
  have hh : 0 < height := one_div_pos.mpr hp
  refine ⟨hh, ?_, ?_⟩
  · apply (div_eq_iff (mul_pos (by norm_num) hh).ne').2
    unfold height
    field_simp
    nlinarith [Real.sq_sqrt (show 0 ≤ (501029 : ℝ) by norm_num)]
  let x := 2 * Real.pi / Real.sqrt 501029
  have hx : (6/708 : ℝ) < x := (lt_div_iff₀ hp).mpr (by linarith [Real.pi_gt_three])
  have hy : x < (8/707 : ℝ) := (div_lt_iff₀ hp).mpr (by linarith [Real.pi_lt_four])
  unfold height
  rw [mul_one_div]
  change 95/100 < Real.exp (-x) ∧ Real.exp (-x) ≤ 992/1000
  constructor
  · linarith [Real.add_one_le_exp (-x)]
  · rw [Real.exp_neg, ← one_div]
    exact (div_le_iff₀ (Real.exp_pos x)).mpr (by linarith [Real.add_one_le_exp x])

abbrev Form := CuspForm (gammaLevel 501029) 2

def AxisCertificate (f : Form) : Prop :=
  ∃ Q : ℝ → ℝ, TwoWindows Q (38/100) (40/100) (93/100) (95/100) (992/1000) ∧
    ∀ t ∈ Ici height, primeAxis f t =
      ((Real.exp (-(2*Real.pi*t)) * Q (Real.exp (-(2*Real.pi*t))) : ℝ) : ℂ)

theorem axis_order {f : Form} {c : ℂ}
    (he : ∀ n : ℕ, n ≠ 0 → (qExpansion 1 f).coeff (501029*n) = c * (qExpansion 1 f).coeff n)
    (hs : AxisCertificate f) :
    c = 1 ∧ analyticOrderAt (ModularForm.L (by decide : (0 : ℤ) < 2) f) 1 ≤ 4 := by
  let _ : Fact (Nat.Prime 501029) := ⟨prime501029⟩
  obtain ⟨Q,hq,hS⟩ := hs
  obtain ⟨hp,hfix,hl,hu⟩ := height_bounds
  have hn : primeAxis f height ≠ 0 := by
    rw [hS height le_rfl]
    exact ofReal_ne_zero.mpr (mul_pos (Real.exp_pos _) (hq.late _ ⟨hl.le,hu⟩)).ne'
  obtain ⟨hc,hinv,hM⟩ := primeAxis_real_kernel f hp (by simpa using hfix) he hn (by
    intro t ht
    rw [hS t ht, ofReal_re])
  refine ⟨hc, ?_⟩
  rw [order_L_eq_completed, hM]
  exact hq.mellin_order (N := 501029) (B := 2*Real.pi) (w := fun t => (primeAxis f t).re)
    (by norm_num) (by positivity) hp hfix hl hu (by unfold primeAxis; fun_prop)
    (by simpa using hinv) (by intro t ht; rw [hS t ht, ofReal_re])

theorem reduction (h : ExactLevelData (model ℤ)) :
    ∃ f : Form, GoodHecke 501029 (fun n => (qExpansion 1 f).coeff n) ∧
      TraceAgreement (model ℤ) f ∧
      (∀ n : ℕ, n ≠ 0 → ‖(qExpansion 1 f).coeff n‖ ≤ (n : ℝ)^2) ∧
      (AxisCertificate f →
        let L := ModularForm.L (by decide : (0 : ℤ) < 2) f
        (qExpansion 1 f).coeff 501029 = 1 ∧ analyticOrderAt L 1 ≤ 4 ∧
        (L 1 = 0 →
          (analyticOrderAt L 1 = 4 ∧ iteratedDeriv 2 L 1 = 0) ∨
          (analyticOrderAt L 1 = 2 ∧ iteratedDeriv 2 L 1 ≠ 0))) := by
  let _ : Fact (Nat.Prime 501029) := ⟨prime501029⟩
  obtain ⟨N, hs, supp, f, ho, hm, hg, bad, ht⟩ := h
  have he := exact_level hs supp
  subst N
  have hn (q : ℕ) (hq : q.Prime) (hne : q ≠ 501029) : ¬ q ∣ 501029 :=
    fun hd => hne ((Nat.prime_dvd_prime_iff_eq hq prime501029).mp hd)
  have tr : TraceAgreement (model ℤ) f := by
    intro q hq hne
    exact ht q hq (fun hd => hn q hq hne ((supp q hq).mpr hd)) (hn q hq hne)
  let a := fun n => (qExpansion 1 f).coeff n
  have hpow (j : ℕ) : a (501029^(j+1)) = a 501029 * a (501029^j) := by
    cases j with
    | zero => rw [pow_zero,pow_one,show a 1 = 1 from ho,mul_one]
    | succ j => exact bad 501029 j prime501029 dvd_rfl
  have hm' := mul_prime_of_powers (a := a) prime501029 hm hpow
  refine ⟨f, ⟨ho,hm,fun q hq hl j => hg q j hq (hn q hq hl.ne)⟩, tr,
    prime_form_growth f tr ho hm hg hm', ?_⟩
  intro hc
  obtain ⟨hc',hu⟩ := axis_order hm' hc
  rw [hc'] at hm'
  exact ⟨hc',hu,prime_order_two_or_four f (by simpa using hm') hu⟩

end Curve501029A1

#print axioms prime_order_two_or_four
#print axioms Curve501029A1.height_bounds
#print axioms Curve501029A1.axis_order
#print axioms Curve501029A1.reduction

end BSD
