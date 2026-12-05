module

public import BSDMomentBound
public import Mathlib.Analysis.MellinTransform
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Linarith

/-!
# Logarithmic moments of rapidly decaying Mellin kernels

Each derivative inserts one factor of `log t`. Rapid decay at both endpoints
allows this step to be repeated at every order.
-/

@[expose] public section

namespace BSD

open Asymptotics Filter MeasureTheory Set
open scoped Topology

private theorem rapidMellin_hasDerivAt {f : ℝ → ℂ}
    (hLoc : LocallyIntegrableOn f (Ioi 0))
    (hTop : ∀ a : ℝ, f =O[atTop] (fun t => t ^ (-a)))
    (hBot : ∀ b : ℝ, f =O[𝓝[>] 0] (fun t => t ^ (-b))) (s : ℂ) :
    HasDerivAt (mellin f) (mellin (fun t => Real.log t • f t) s) s :=
  (mellin_hasDerivAt_of_isBigO_rpow hLoc (hTop (s.re + 1))
    (by linarith) (hBot (s.re - 1)) (by linarith)).2

private theorem log_smul_rapid {f : ℝ → ℂ}
    (hLoc : LocallyIntegrableOn f (Ioi 0))
    (hTop : ∀ a : ℝ, f =O[atTop] (fun t => t ^ (-a)))
    (hBot : ∀ b : ℝ, f =O[𝓝[>] 0] (fun t => t ^ (-b))) :
    LocallyIntegrableOn (fun t => Real.log t • f t) (Ioi 0) ∧
    (∀ a : ℝ, (fun t => Real.log t • f t) =O[atTop] (fun t => t ^ (-a))) ∧
    (∀ b : ℝ, (fun t => Real.log t • f t) =O[𝓝[>] 0] (fun t => t ^ (-b))) := by
  have hLog : ContinuousOn Real.log (Ioi (0 : ℝ)) :=
    continuousOn_of_forall_continuousAt fun t ht => Real.continuousAt_log (ne_of_gt ht)
  exact ⟨hLoc.continuousOn_smul isOpen_Ioi.isLocallyClosed hLog,
    fun a => isBigO_rpow_top_log_smul (show a < a + 1 by linarith) (hTop (a + 1)),
    fun b => isBigO_rpow_zero_log_smul (show b - 1 < b by linarith) (hBot (b - 1))⟩

private theorem log_pow_smul_rapid {f : ℝ → ℂ}
    (hLoc : LocallyIntegrableOn f (Ioi 0))
    (hTop : ∀ a : ℝ, f =O[atTop] (fun t => t ^ (-a)))
    (hBot : ∀ b : ℝ, f =O[𝓝[>] 0] (fun t => t ^ (-b))) (r : ℕ) :
    LocallyIntegrableOn (fun t => Real.log t ^ r • f t) (Ioi 0) ∧
    (∀ a : ℝ, (fun t => Real.log t ^ r • f t) =O[atTop] (fun t => t ^ (-a))) ∧
    (∀ b : ℝ, (fun t => Real.log t ^ r • f t) =O[𝓝[>] 0] (fun t => t ^ (-b))) := by
  induction r with
  | zero => simpa only [pow_zero, one_smul] using And.intro hLoc (And.intro hTop hBot)
  | succ r ih =>
    simpa only [pow_succ', mul_smul] using log_smul_rapid ih.1 ih.2.1 ih.2.2

theorem iteratedDeriv_mellin_eq_log_moments {f : ℝ → ℂ}
    (hLoc : LocallyIntegrableOn f (Ioi 0))
    (hTop : ∀ a : ℝ, f =O[atTop] (fun t => t ^ (-a)))
    (hBot : ∀ b : ℝ, f =O[𝓝[>] 0] (fun t => t ^ (-b))) (r : ℕ) :
    iteratedDeriv r (mellin f) = mellin (fun t => Real.log t ^ r • f t) := by
  induction r generalizing f with
  | zero => simp
  | succ r ih =>
    have hDeriv : deriv (mellin f) = mellin (fun t => Real.log t • f t) :=
      funext fun s => (rapidMellin_hasDerivAt hLoc hTop hBot s).deriv
    obtain ⟨hLogLoc, hLogTop, hLogBot⟩ := log_smul_rapid hLoc hTop hBot
    rw [iteratedDeriv_succ', hDeriv, ih hLogLoc hLogTop hLogBot]
    simp only [pow_succ, mul_smul]

theorem integrableOn_log_moment {w : ℝ → ℝ}
    (hLoc : LocallyIntegrableOn (fun t => (w t : ℂ)) (Ioi 0))
    (hTop : ∀ b : ℝ, (fun t => (w t : ℂ)) =O[atTop] (fun t => t ^ (-b)))
    (hBot : ∀ b : ℝ, (fun t => (w t : ℂ)) =O[𝓝[>] 0] (fun t => t ^ (-b))) (j : ℕ) :
    IntegrableOn (fun t => Real.log t ^ j * w t) (Ioi 0) := by
  obtain ⟨hLogLoc, hLogTop, hLogBot⟩ := log_pow_smul_rapid hLoc hTop hBot j
  have hConv : MellinConvergent (fun t => Real.log t ^ j • (w t : ℂ)) 1 :=
    mellinConvergent_of_isBigO_rpow hLogLoc (hLogTop 2)
      (by norm_num) (hLogBot 0) (by norm_num)
  have hComplex : IntegrableOn (fun t => Real.log t ^ j • (w t : ℂ)) (Ioi 0) := by
    simpa only [MellinConvergent, sub_self, Complex.cpow_zero, one_smul] using hConv
  simpa only [IntegrableOn, Complex.reCLM_apply, Complex.real_smul, ← Complex.ofReal_mul,
    Complex.ofReal_re]
    using Complex.reCLM.integrable_comp hComplex

/-- A polynomial in `log t` that removes cancellation in a real Mellin kernel
gives an upper bound on the order of its Mellin transform at one. -/
theorem analyticOrderAt_mellin_one_le_of_polynomial_test {w : ℝ → ℝ} {m : ℕ}
    (a : ℕ → ℝ)
    (hLoc : LocallyIntegrableOn (fun t => (w t : ℂ)) (Ioi 0))
    (hTop : ∀ b : ℝ, (fun t => (w t : ℂ)) =O[atTop] (fun t => t ^ (-b)))
    (hBot : ∀ b : ℝ, (fun t => (w t : ℂ)) =O[𝓝[>] 0] (fun t => t ^ (-b)))
    (hNonneg : ∀ᵐ t ∂volume.restrict (Ioi 0),
      0 ≤ ∑ j ∈ Finset.range (m + 1), a j * (Real.log t ^ j * w t))
    (hMass : 0 < (volume.restrict (Ioi 0)) (Function.support (fun t =>
      ∑ j ∈ Finset.range (m + 1), a j * (Real.log t ^ j * w t)))) :
    analyticOrderAt (mellin (fun t => (w t : ℂ))) 1 ≤ (m : ℕ∞) := by
  have hDiff : Differentiable ℂ (mellin (fun t => (w t : ℂ))) :=
    fun s => (rapidMellin_hasDerivAt hLoc hTop hBot s).differentiableAt
  refine analyticOrderAt_le_of_polynomial_moment_test a (hDiff.analyticAt 1) ?_
    (fun j _ => integrableOn_log_moment hLoc hTop hBot j) hNonneg hMass
  intro j _
  rw [iteratedDeriv_mellin_eq_log_moments hLoc hTop hBot, mellin]
  simp only [sub_self, Complex.cpow_zero, one_smul, Complex.real_smul,
    ← Complex.ofReal_mul, integral_complex_ofReal]

#print axioms iteratedDeriv_mellin_eq_log_moments
#print axioms integrableOn_log_moment
#print axioms analyticOrderAt_mellin_one_le_of_polynomial_test

end BSD
