module

public import BSDPrimeTrace
import BSDDiscriminantObstruction
import Mathlib.Tactic.FieldSimp

/-! At prime level a normalized weight-two U-eigenform has eigenvalue ±1. -/

@[expose] public section
namespace BSD

open UpperHalfPlane ModularGroup Filter
open scoped Topology MatrixGroups

variable {p : ℕ} [Fact p.Prime] (f : CuspForm (gammaLevel p) 2)

theorem primeFricke_eigen (c : ℂ)
    (he : ∀ n : ℕ, (qExpansion 1 f).coeff (p*n) = c * (qExpansion 1 f).coeff n)
    (z : ℍ) : primeFricke f z = -(c * f z) := by
  let g := CuspForm.translate f (S : GL (Fin 2) ℝ)
  apply eq_neg_of_add_eq_zero_left
  apply weight_two_zero (fun w => primeFricke f w + c * f w) (prime_trace_S f c he) _ _ _ z
  · intro w
    have hw : (1 : ℝ) ∈ (gammaLevel p).strictPeriods := by
      rw [← CongruenceSubgroup.strictWidthInfty_Gamma0 p]
      exact (gammaLevel p).strictWidthInfty_mem_strictPeriods
    have hd : dilate p (T • w) = (p : ℝ) +ᵥ dilate p w := by
      apply UpperHalfPlane.ext
      rw [modular_T_smul, coe_vadd]
      simp [dilate, mul_add]
    unfold primeFricke
    rw [hd, SlashInvariantForm.vAdd_apply_of_mem_strictPeriods g _ (chart_period p S),
      modular_T_smul, SlashInvariantForm.vAdd_apply_of_mem_strictPeriods f _ hw]
  · have hg := UpperHalfPlane.mdifferentiable_iff.mp g.holo'
    have hf := UpperHalfPlane.mdifferentiable_iff.mp f.holo'
    have hp (w : ℂ) (hw : 0 < w.im) : 0 < ((p : ℂ) * w).im := by
      simpa using mul_pos (Nat.cast_pos.mpr (NeZero.pos p) : (0 : ℝ) < p) hw
    have hd : Differentiable ℂ (fun w : ℂ => (p : ℂ)*w) := by fun_prop
    have hc := hg.comp hd.differentiableOn (s := {w : ℂ | 0 < w.im}) (fun w hw => hp w hw)
    refine ((hc.const_mul (p : ℂ)).add (hf.const_mul c)).congr ?_
    intro w hw
    simp only [Pi.add_apply, Function.comp_apply, primeFricke, g, dilate, ofComplex_apply_of_im_pos hw,
      ofComplex_apply_of_im_pos (hp w hw)]
    rfl
  · have hg : Tendsto (fun w : ℍ => g w) atImInfty (𝓝 0) :=
      CuspFormClass.zero_at_infty_slash f S
    have hf : Tendsto (fun w : ℍ => f w) atImInfty (𝓝 0) := CuspFormClass.zero_at_infty f
    simpa only [mul_zero, add_zero] using!
      ((hg.comp (dilate_tendsto p)).const_mul (p : ℂ)).add (hf.const_mul c)

theorem prime_eigenvalue_sq (c : ℂ) (ho : (qExpansion 1 f).coeff 1 = 1)
    (he : ∀ n : ℕ, (qExpansion 1 f).coeff (p*n) = c * (qExpansion 1 f).coeff n) :
    c ^ 2 = 1 := by
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne p
  have he' (w : ℍ) : f (S • dilate p w) = -(c * f w) * ((p : ℂ) * (w : ℂ)^2) := by
    have h := primeFricke_eigen f c he w
    rw [primeFricke_apply] at h
    exact (div_eq_iff (by simp [hp, w.ne_zero])).mp h
  by_contra hn
  have hf : (⇑f : ℍ → ℂ) = 0 := by
    funext z
    have hi : S • dilate p (S • dilate p z) = z := by
      apply UpperHalfPlane.ext
      rw [modular_S_smul (dilate p z), modular_S_smul]
      simp only [dilate, inv_neg, mul_inv_rev, neg_mul, inv_inv, neg_neg]
      field_simp
    have hz : ((S • dilate p z : ℍ) : ℂ) = (-((p : ℂ)*z))⁻¹ := by
      rw [modular_S_smul]
      rfl
    have h : f z = c^2 * f z := by
      calc
        f z = f (S • dilate p (S • dilate p z)) := congrArg f hi.symm
        _ = c^2 * f z := by
          rw [he', he', hz, inv_pow, neg_sq]
          field_simp
    apply (mul_eq_zero.mp (show (c^2-1)*f z = 0 by rw [sub_mul, one_mul, ← h, sub_self])).resolve_left
    exact sub_ne_zero.mpr hn
  rw [hf] at ho
  simp [qExpansion_zero] at ho

#print axioms primeFricke_eigen
#print axioms prime_eigenvalue_sq

end BSD
