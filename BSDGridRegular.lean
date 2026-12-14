module

public import BSDGridSynthesis
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Tactic.FunProp

/-! Regularity of the primitive is inherited from one compactly
supported basis function on the positive axis. -/

@[expose] public section
namespace BSD.Grid

open Asymptotics Filter MeasureTheory Set
open scoped Topology

def cells : Submodule ℂ (ℝ → ℂ) where
  carrier := {f | ContinuousOn f (Ioi 0) ∧ (∀ᶠ t in atTop, f t = 0) ∧ (∀ᶠ t in 𝓝 0, f t = 0)}
  zero_mem' := ⟨continuousOn_const, Eventually.of_forall (fun _ => rfl),
    Eventually.of_forall (fun _ => rfl)⟩
  add_mem' := by
    rintro f g ⟨hf,tf,bf⟩ ⟨hg,tg,bg⟩
    refine ⟨hf.add hg, ?_, ?_⟩
    · filter_upwards [tf,tg] with t ht ht'
      simp [ht, ht']
    · filter_upwards [bf,bg] with t ht ht'
      simp [ht, ht']
  smul_mem' := by
    rintro c f ⟨hf,tf,bf⟩
    refine ⟨continuousOn_const.smul hf, ?_, ?_⟩
    · filter_upwards [tf] with t ht
      simp [ht]
    · filter_upwards [bf] with t ht
      simp [ht]

theorem atom_mem {b : ℝ → ℂ} (hb : b ∈ cells) (u : ℝ) (i : ℤ) : atom u b i ∈ cells := by
  obtain ⟨hc,ht,hz⟩ := hb
  let c := Real.exp (i*u)
  have hp : 0 < c := Real.exp_pos _
  have h0 : Tendsto (fun t : ℝ => c*t) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := c)).mul (show Tendsto (fun t : ℝ => t) (𝓝 0) (𝓝 0) from tendsto_id)
  have h1 : Tendsto (fun t : ℝ => c*t) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos hp).2 tendsto_id
  refine ⟨continuousOn_const.mul (hc.comp (f := fun t => c*t)
    (by fun_prop) (fun t ht => mul_pos hp ht)), ?_, ?_⟩
  · filter_upwards [h1.eventually ht] with t he
    exact mul_eq_zero_of_right _ he
  · filter_upwards [h0.eventually hz] with t he
    exact mul_eq_zero_of_right _ he

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

private theorem integrate_mem (U : Submodule ℂ V) {b : ℕ → V} {v : V}
    (hv : v ∈ U) (hb : ∀ n, b n ∈ U) (n : ℕ) : integrate v b n ∈ U := by
  induction n using Nat.twoStepInduction with
  | zero => simpa only [integrate] using U.zero_mem
  | one => simpa only [integrate] using hv
  | more j h0 h1 =>
    rw [integrate]
    exact U.add_mem (U.sub_mem (U.smul_mem _ h1) h0) (hb _)

theorem source_mem (U : Submodule ℂ V) {a : ℤ → V} (ha : ∀ i, a i ∈ U)
    (m : ℕ) (s : Finset ℕ) (w : ℕ → ℂ) : source a m s w ∈ U := by
  have hf (n : ℕ) : fourth a n ∈ U := by
    apply integrate_mem U U.zero_mem
    intro j
    exact integrate_mem U (ha _) (fun _ => U.add_mem (ha _) (ha _)) j
  exact U.sum_mem fun n _ => U.smul_mem _ (U.sub_mem (hf _) (U.smul_mem _ (hf _)))

theorem corrected_mem (U : Submodule ℂ V) {a : ℤ → V} (ha : ∀ i, a i ∈ U)
    (m : ℕ) (s : Finset ℕ) (w : ℕ → ℂ) : corrected a m s w ∈ U := by
  have hp (n : ℕ) : pair a n ∈ U := U.add_mem (ha _) (ha _)
  have hr : raw a s w ∈ U :=
    U.add_mem (U.smul_mem _ (ha _)) (U.sum_mem fun n _ => U.smul_mem _ (hp n))
  exact U.sub_mem (U.sub_mem hr (U.smul_mem _ (ha _))) (U.smul_mem _ (hp _))

theorem rapid {a : ℝ → ℂ} (h : a ∈ cells) :
    LocallyIntegrableOn a (Ioi 0) ∧
    (∀ r : ℝ, a =O[atTop] (fun t => t ^ (-r))) ∧
    (∀ r : ℝ, a =O[𝓝[>] 0] (fun t => t ^ (-r))) := by
  obtain ⟨hc,ht,hz⟩ := h
  refine ⟨hc.locallyIntegrableOn measurableSet_Ioi, ?_, ?_⟩
  · intro r
    refine IsBigO.of_bound 0 ?_
    filter_upwards [ht] with t he
    simp [he]
  · intro r
    refine IsBigO.of_bound 0 ?_
    filter_upwards [hz.filter_mono nhdsWithin_le_nhds] with t he
    simp [he]

theorem admissible {a : ℝ → ℂ} (h : a ∈ cells) :
    (∀ s, MellinConvergent a s) ∧ AnalyticAt ℂ (mellin a) 1 := by
  obtain ⟨hl,ht,hz⟩ := rapid h
  have hd : Differentiable ℂ (mellin a) := fun s =>
    mellin_differentiableAt_of_isBigO_rpow hl (ht (s.re + 1)) (by linarith)
      (hz (s.re - 1)) (by linarith)
  exact ⟨fun s => mellinConvergent_of_isBigO_rpow hl (ht (s.re + 1)) (by linarith)
    (hz (s.re - 1)) (by linarith), hd.analyticAt 1⟩

#print axioms atom_mem
#print axioms source_mem
#print axioms corrected_mem
#print axioms rapid
#print axioms admissible

end BSD.Grid
