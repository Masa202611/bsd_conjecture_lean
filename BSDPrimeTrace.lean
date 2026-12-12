module

public import BSDPrimeInversion
public import BSDPrimeDetermination
import Mathlib.NumberTheory.ModularForms.LevelOne.Basic
import BSDDiscriminantObstruction
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! A weight-two trace to level one, using the two generators. -/

@[expose] public section
namespace BSD

open UpperHalfPlane ModularGroup Filter Finset
open scoped Topology MatrixGroups ModularForm

theorem weight_two_zero (H : ℍ → ℂ)
    (hs : ∀ z : ℍ, H (S • z) = (z : ℂ)^2 * H z)
    (ht : ∀ z : ℍ, H (T • z) = H z)
    (hh : DifferentiableOn ℂ (H ∘ ofComplex) {z | 0 < z.im})
    (hi : Tendsto H atImInfty (𝓝 0)) (z : ℍ) : H z = 0 := by
  have inv : ∀ A : SL(2, ℤ), H ∣[(2 : ℤ)] A = H := by
    apply SlashInvariantForm.slash_action_generators_SL2Z
    · funext w
      apply (ModularForm.slash_action_eq'_iff 2 H S w).mpr
      simpa using hs w
    · funext w
      apply (ModularForm.slash_action_eq'_iff 2 H T w).mpr
      simpa using ht w
  let F : CuspForm (gammaLevel 7) 2 := {
    toFun := H
    holo' := mdifferentiable_iff.mpr hh
    slash_action_eq' := by
      rintro _ ⟨A, _, rfl⟩
      exact inv A
    zero_at_cusps' := by
      intro c hc
      rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
      rw [OnePoint.isZeroAt_iff_forall_SL2Z hc]
      intro A _
      rw [inv]
      exact hi }
  let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hf := prime_determination (by decide : 6 ≤ 7) F 0 (fun j hj hle => by omega)
  exact DFunLike.congr_fun hf z

variable {p : ℕ} [Fact p.Prime] (f : CuspForm (gammaLevel p) 2)

noncomputable def primeFricke (z : ℍ) : ℂ :=
  p * CuspForm.translate f (S : GL (Fin 2) ℝ) (dilate p z)

theorem primeFricke_apply (z : ℍ) :
    primeFricke f z = f (S • dilate p z) / ((p : ℂ) * (z : ℂ)^2) := by
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne p
  unfold primeFricke
  rw [CuspForm.coe_translate, ← ModularForm.SL_slash, ModularForm.SL_slash_apply]
  simp [zpow_neg]
  rw [show (dilate p z : ℂ) = (p : ℂ) * z from rfl]
  field_simp

theorem prime_trace_S (c : ℂ)
    (he : ∀ n : ℕ, (qExpansion 1 f).coeff (p*n) = c * (qExpansion 1 f).coeff n)
    (z : ℍ) : primeFricke f (S • z) + c * f (S • z) =
      (z : ℂ)^2 * (primeFricke f z + c * f z) := by
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne p
  have h := sum_nonzero_inversion f z
  have hm : 0 ∈ range p := mem_range.mpr (NeZero.pos p)
  rw [sum_erase_eq_sub hm, sum_erase_eq_sub hm, cusp_average p f c he,
    cusp_average p f c he] at h
  have h1 : S • dilate p z = branch p 0 (S • z) := by
    apply UpperHalfPlane.ext
    rw [modular_S_smul z, modular_S_smul]
    simp only [dilate, branch, Nat.cast_zero, add_zero, div_eq_mul_inv, mul_inv_rev, inv_neg, neg_mul]
  have h2 : S • dilate p (S • z) = branch p 0 z := by
    apply UpperHalfPlane.ext
    rw [modular_S_smul z, modular_S_smul]
    simp only [dilate, branch, Nat.cast_zero, add_zero, div_eq_mul_inv, mul_inv_rev, inv_neg, neg_mul, inv_inv, neg_neg]
  have hz : ((S • z : ℍ) : ℂ) = (-(z : ℂ))⁻¹ := by rw [modular_S_smul]
  rw [primeFricke_apply, primeFricke_apply, h1, h2, hz, inv_pow, neg_sq]
  field_simp
  linear_combination h

#print axioms weight_two_zero
#print axioms primeFricke_apply
#print axioms prime_trace_S

end BSD
