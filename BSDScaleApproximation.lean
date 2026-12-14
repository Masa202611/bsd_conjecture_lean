module

public import Curve501029A1Lower
import Mathlib.Tactic.Linarith

/-! Approximation in weighted integral norm suffices. Each moment can
use a different pair of kernels. A fixed numerical tolerance does not suffice. -/

@[expose] public section
namespace BSD.Scale

open Asymptotics Filter MeasureTheory UpperHalfPlane Complex Set
open scoped Topology

variable {Γ : Subgroup (GL (Fin 2) ℝ)} {k : ℤ}

noncomputable def weighted (a : ℝ → ℂ) (j : ℕ) (t : ℝ) : ℂ := Real.log t ^ j • a t

/-- Error bounds apply to integrable functions, so a divergent integral
cannot pass the test through the default value of the Bochner integral. -/
structure Approx (f : CuspForm Γ k) (r j : ℕ) (ε : ℝ) (a : ℝ → ℂ) : Prop where
  loc : LocallyIntegrableOn a (Ioi 0)
  top : ∀ b : ℝ, a =O[atTop] (fun t => t ^ (-b))
  bot : ∀ b : ℝ, a =O[𝓝[>] 0] (fun t => t ^ (-b))
  int : IntegrableOn (weighted a j) (Ioi 0)
  residual : IntegrableOn (weighted (fun t => f (ofComplex (I*t))) j - weighted a j) (Ioi 0)
  bound : (∫ t in Ioi (0 : ℝ), ‖weighted (fun x => f (ofComplex (I*x))) j t - weighted a j t‖) ≤ ε
  decomposition : ∃ (u v : ℝ) (g h : ℝ → ℂ), u ≠ 0 ∧ v ≠ 0 ∧
    (∀ s, MellinConvergent g s) ∧ (∀ s, MellinConvergent h s) ∧
    AnalyticAt ℂ (mellin g) 1 ∧ AnalyticAt ℂ (mellin h) 1 ∧
    a = fun t => (diff u)^[r] g t + (diff v)^[r] h t

theorem Approx.lower {f : CuspForm Γ k} {r j : ℕ} {ε : ℝ} {a : ℝ → ℂ}
    (h : Approx f r j ε a) : (r : ℕ∞) ≤ analyticOrderAt (mellin a) 1 := by
  obtain ⟨u,v,g,b,hu,hv,hg,hb,ag,ab,eq⟩ := h.decomposition
  rw [eq]
  exact two_scale_lower hu hv hg hb ag ab r

theorem Approx.moment_bound {f : CuspForm Γ k} {r j : ℕ} {ε : ℝ} {a : ℝ → ℂ}
    (h : Approx f r j ε a) (hj : j < r) : ‖axisMoment f j‖ ≤ ε := by
  have pos : 0 < analyticOrderAt (mellin a) 1 :=
    lt_of_lt_of_le (by exact_mod_cast (Nat.zero_le j).trans_lt hj) h.lower
  have ha := (analyticOrderAt_ne_zero.mp pos.ne').1
  have hz := (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero ha).mp h.lower j hj
  rw [iteratedDeriv_mellin_eq_log_moments h.loc h.top h.bot, mellin] at hz
  simp only [sub_self, cpow_zero, one_smul] at hz
  have he : (∫ t in Ioi (0 : ℝ), weighted a j t) = 0 := hz
  let F := weighted (fun t => f (ofComplex (I*t))) j
  have hi : IntegrableOn (F - weighted a j) (Ioi 0) := h.residual
  have ht : IntegrableOn F (Ioi 0) := by
    simpa only [sub_add_cancel] using hi.add h.int
  change ‖∫ t in Ioi (0 : ℝ), F t‖ ≤ ε
  rw [← sub_zero (∫ t in Ioi (0 : ℝ), F t), ← he, ← integral_sub ht h.int]
  exact (norm_integral_le_integral_norm _).trans h.bound

def Approximable (f : CuspForm Γ k) (r j : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ a, Approx f r j ε a

theorem Approximable.vanish {f : CuspForm Γ k} {r j : ℕ}
    (h : Approximable f r j) (hj : j < r) : axisMoment f j = 0 := by
  by_contra hn
  have hp := norm_pos_iff.mpr hn
  obtain ⟨a,ha⟩ := h _ (half_pos hp)
  exact (half_lt_self hp).not_ge (ha.moment_bound hj)

theorem approx_lower [Γ.IsArithmetic] (hk : 0 < k) {f : CuspForm Γ k} {r : ℕ}
    (h : ∀ j < r, Approximable f r j) :
    (r : ℕ∞) ≤ analyticOrderAt (ModularForm.L hk f) 1 :=
  (order_ge_iff_moments hk f r).mpr fun j hj => (h j hj).vanish hj

end BSD.Scale

namespace BSD.Curve501029A1
open UpperHalfPlane

theorem order_four_of_approximation (h : ExactLevelData (model ℤ)) :
    ∃ f : Form, GoodHecke 501029 (fun n => (qExpansion 1 f).coeff n) ∧
      TraceAgreement (model ℤ) f ∧
      ∀ P Q : ℝ → ℝ, Series f P Q → Margins P →
        Scale.Approximable f 4 0 → Scale.Approximable f 4 2 →
        analyticOrderAt (ModularForm.L (by decide : (0 : ℤ) < 2) f) 1 = 4 := by
  obtain ⟨f,hf,ht,hc⟩ := combined_tests h
  refine ⟨f,hf,ht,?_⟩
  intro P Q hs hp h0 h2
  exact (hc P Q hs hp).2.1.mpr ⟨h0.vanish (by decide), h2.vanish (by decide)⟩

end BSD.Curve501029A1

#print axioms BSD.Scale.Approx.lower
#print axioms BSD.Scale.Approx.moment_bound
#print axioms BSD.Scale.Approximable.vanish
#print axioms BSD.Scale.approx_lower
#print axioms BSD.Curve501029A1.order_four_of_approximation
