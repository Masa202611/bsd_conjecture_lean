module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.NumberTheory.ModularForms.DedekindEta
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.NormNum
import Mathlib.Topology.Separation.Connected

/-! The normalization step after a discriminant comparison of powers. -/

@[expose] public section

namespace BSD

open Filter Polynomial Set
open scoped Topology

/-- A comparison after taking positive powers determines two continuous
functions on a preconnected space once their ratio is normalized at a limit. -/
theorem eq_of_pow_eq_of_tendsto_div {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    {l : Filter X} [l.NeBot] {n : ℕ} (hn : n ≠ 0) {f g : X → ℂ}
    (hf : Continuous f) (hg : Continuous g) (hg₀ : ∀ x, g x ≠ 0)
    (hpow : ∀ x, f x ^ n = g x ^ n) (hNorm : Tendsto (fun x => f x / g x) l (𝓝 1)) : f = g := by
  let r : X → ℂ := fun x => f x / g x
  let P : Polynomial ℂ := Polynomial.X ^ n - 1
  have hP : P ≠ 0 := by
    simpa only [P, map_one] using X_pow_sub_C_ne_zero (R := ℂ) (Nat.pos_of_ne_zero hn) 1
  have hFinite : (range r).Finite := (finite_setOfPred_isRoot hP).subset (by
    rintro _ ⟨x, rfl⟩
    have hx : r x ^ n = 1 := by
      change (f x / g x) ^ n = 1
      rw [div_pow, hpow, div_self (pow_ne_zero _ (hg₀ x))]
    simp [P, Polynomial.IsRoot, hx])
  have hConn : IsPreconnected (range r) := by
    rw [← image_univ]
    exact isPreconnected_univ.image r (hf.div hg hg₀).continuousOn
  have hSub : (range r).Subsingleton := by
    by_contra h
    exact (hConn.infinite_of_nontrivial (not_subsingleton_iff.mp h)) hFinite
  funext x
  have hConst : r = fun _ => r x := by
    funext y
    exact hSub (mem_range_self y) (mem_range_self x)
  have hLim : Tendsto r l (𝓝 (r x)) := by
    rw [hConst]
    exact tendsto_const_nhds
  exact ((div_eq_iff (hg₀ x)).mp (tendsto_nhds_unique hLim hNorm)).trans (one_mul _)

#print axioms eq_of_pow_eq_of_tendsto_div

open UpperHalfPlane in
/-- Once the discriminant comparison gives the twelfth power, normalization
at infinity recovers the level-eleven eta product itself. -/
theorem levelEleven_eq_eta_of_discriminant_comparison {l : Filter ℍ} [l.NeBot]
    {f : ℍ → ℂ} (hf : Continuous f)
    (hPower : ∀ z : ℍ, f z ^ 12 =
      ModularForm.eta z ^ 24 * ModularForm.eta (11 * (z : ℂ)) ^ 24)
    (hNorm : Tendsto (fun z : ℍ => f z /
      (ModularForm.eta z ^ 2 * ModularForm.eta (11 * (z : ℂ)) ^ 2)) l (𝓝 1)) :
    f = fun z : ℍ => ModularForm.eta z ^ 2 * ModularForm.eta (11 * (z : ℂ)) ^ 2 := by
  have hIm (z : ℍ) : 0 < ((11 : ℂ) * (z : ℂ)).im := by
    simpa [Complex.mul_im] using mul_pos (by norm_num : (0 : ℝ) < 11) z.im_pos
  have hEtaAt {z : ℂ} (hz : 0 < z.im) : ContinuousAt ModularForm.eta z :=
    (ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet hz).continuousAt
  have hScale : Continuous (fun z : ℍ => (11 : ℂ) * (z : ℂ)) :=
    continuous_const.mul continuous_coe
  have hEta : Continuous (fun z : ℍ => ModularForm.eta z) :=
    continuous_iff_continuousAt.mpr fun z => (hEtaAt z.im_pos).comp continuous_coe.continuousAt
  have hEtaScaled : Continuous (fun z : ℍ => ModularForm.eta (11 * (z : ℂ))) := by
    change Continuous (ModularForm.eta ∘ fun z : ℍ => (11 : ℂ) * (z : ℂ))
    exact continuous_iff_continuousAt.mpr fun z =>
      ContinuousAt.comp (f := fun w : ℍ => (11 : ℂ) * (w : ℂ))
        (hEtaAt (hIm z)) hScale.continuousAt
  refine eq_of_pow_eq_of_tendsto_div (n := 12) (by decide) hf
    ((hEta.pow 2).mul (hEtaScaled.pow 2)) ?_ ?_ hNorm
  · intro z
    exact mul_ne_zero (pow_ne_zero _ (ModularForm.eta_ne_zero z.im_pos))
      (pow_ne_zero _ (ModularForm.eta_ne_zero (hIm z)))
  · intro z
    rw [mul_pow, ← pow_mul, ← pow_mul]
    exact hPower z

#print axioms levelEleven_eq_eta_of_discriminant_comparison

end BSD
