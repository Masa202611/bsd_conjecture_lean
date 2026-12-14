module

public import BSDMellinMoments
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! A finite difference in log time gives a lower bound on Mellin order.
The dilation includes its Jacobian. Integrability is part of the certificate. -/

@[expose] public section
namespace BSD.Scale

open Complex

noncomputable def symbol (u : ℝ) (s : ℂ) : ℂ := 1 - exp ((1-s)*u)

noncomputable def diff (u : ℝ) (g : ℝ → ℂ) (t : ℝ) : ℂ :=
  g t - (Real.exp u : ℂ) • g (Real.exp u * t)

theorem simple {u : ℝ} (hu : u ≠ 0) : analyticOrderAt (symbol u) 1 = 1 := by
  have hd : HasDerivAt (symbol u) (u : ℂ) 1 := by
    have h := ((((hasDerivAt_id' (1 : ℂ)).const_sub 1).mul_const (u : ℂ)).cexp).const_sub 1
    simp only [sub_self, zero_mul, exp_zero, one_mul, neg_mul, neg_neg] at h
    exact h
  exact (show AnalyticAt ℂ (symbol u) 1 by unfold symbol; fun_prop).analyticOrderAt_eq_one_of_zero_deriv_ne_zero
    (by simp [symbol]) (by rw [hd.deriv]; exact ofReal_ne_zero.mpr hu)

theorem transform (u : ℝ) {g : ℝ → ℂ} {s : ℂ} (hg : MellinConvergent g s) :
    HasMellin (diff u g) s (symbol u s * mellin g s) := by
  have hp := Real.exp_pos u
  have hc := (MellinConvergent.comp_mul_left hp).mpr hg
  obtain ⟨h1,h2⟩ := hasMellin_sub hg (hc.const_smul (Real.exp u : ℂ))
  refine ⟨h1, h2.trans ?_⟩
  rw [mellin_const_smul, mellin_comp_mul_left g s hp, smul_eq_mul, smul_eq_mul,
    cpow_def_of_ne_zero (ofReal_ne_zero.mpr hp.ne'), ← ofReal_log hp.le, Real.log_exp,
    ← mul_assoc, ofReal_exp, ← exp_add, symbol, show (u : ℂ) + u * -s = (1-s)*u by ring]
  ring

theorem iterate_transform (u : ℝ) (r : ℕ) {g : ℝ → ℂ} {s : ℂ} (hg : MellinConvergent g s) :
    HasMellin ((diff u)^[r] g) s (symbol u s ^ r * mellin g s) := by
  induction r with
  | zero => simpa using (show HasMellin g s (mellin g s) from ⟨hg,rfl⟩)
  | succ r ih =>
    rw [Function.iterate_succ_apply', pow_succ', mul_assoc, ← ih.2]
    exact transform u ih.1

/-- Two different steps may be used. The summands may cancel further. -/
theorem two_scale_lower {u v : ℝ} (hu : u ≠ 0) (hv : v ≠ 0)
    {g h : ℝ → ℂ} (hg : ∀ s, MellinConvergent g s) (hh : ∀ s, MellinConvergent h s)
    (ag : AnalyticAt ℂ (mellin g) 1) (ah : AnalyticAt ℂ (mellin h) 1) (r : ℕ) :
    (r : ℕ∞) ≤ analyticOrderAt
      (mellin (fun t => (diff u)^[r] g t + (diff v)^[r] h t)) 1 := by
  have he : mellin (fun t => (diff u)^[r] g t + (diff v)^[r] h t) =
      (symbol u ^ r * mellin g) + (symbol v ^ r * mellin h) := by
    funext s
    have a := iterate_transform u r (hg s)
    have b := iterate_transform v r (hh s)
    rw [(hasMellin_add a.1 b.1).2, a.2, b.2]
    rfl
  rw [he]
  refine le_trans (le_min ?_ ?_) le_analyticOrderAt_add
  · have ha : AnalyticAt ℂ (symbol u) 1 := by unfold symbol; fun_prop
    rw [analyticOrderAt_mul (ha.pow r) ag, analyticOrderAt_pow ha, simple hu, nsmul_eq_mul, mul_one]
    exact le_self_add
  · have ha : AnalyticAt ℂ (symbol v) 1 := by unfold symbol; fun_prop
    rw [analyticOrderAt_mul (ha.pow r) ah, analyticOrderAt_pow ha, simple hv, nsmul_eq_mul, mul_one]
    exact le_self_add

#print axioms simple
#print axioms transform
#print axioms iterate_transform
#print axioms two_scale_lower

end BSD.Scale
