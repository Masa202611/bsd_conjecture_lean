module

public import BSDCuspCharts
public import BSDLevelScaling
public import Mathlib.NumberTheory.ModularForms.Discriminant
import Mathlib.Tactic.FieldSimp

/-! Transformation and cusp estimates for the level-eleven discriminant quotient. -/

@[expose] public section

namespace BSD.ElevenA1

open UpperHalfPlane ModularGroup Filter
open scoped MatrixGroups Topology

local notation "Δ" => ModularForm.discriminant
local notation "Q" => Function.Periodic.qParam

noncomputable def ratio (f : CuspForm levelElevenGroup 2) (z : ℍ) : ℂ :=
  (f z / etaTrace z) ^ 12

theorem ratio_delta (f : CuspForm levelElevenGroup 2) (z : ℍ) :
    ratio f z = f z ^ 12 / (Δ z * Δ (dilate 11 z)) := by
  simp only [ratio, etaTrace, div_pow, mul_pow, ← pow_mul, ModularForm.discriminant, dilate]
  norm_num

private theorem delta_action (A : SL(2, ℤ)) (z : ℍ) :
    Δ (A • z) = denom A z ^ 12 * Δ z := by
  have h := SlashInvariantForm.slash_action_eqn'' CuspForm.discriminant
    (show (A : GL (Fin 2) ℝ) ∈ 𝒮ℒ from ⟨A, rfl⟩) z
  simpa only [CuspForm.coe_discriminant, zpow_ofNat] using! h

theorem ratio_invariant (f : CuspForm levelElevenGroup 2)
    {A : SL(2, ℤ)} (hA : A ∈ CongruenceSubgroup.Gamma0 11) (z : ℍ) :
    ratio f (A • z) = ratio f z := by
  have hf : f (A • z) = denom A z ^ 2 * f z := by
    simpa only [zpow_ofNat] using! SlashInvariantForm.slash_action_eqn'' f
      (show (A : GL (Fin 2) ℝ) ∈ levelElevenGroup from ⟨A, hA, rfl⟩) z
  have hd : Δ (dilate 11 (A • z)) = denom A z ^ 12 * Δ (dilate 11 z) := by
    obtain ⟨B, hb⟩ := dilation_matrix hA
    rw [(hb z).1, delta_action, (hb z).2]
  rw [ratio_delta, ratio_delta, hf, delta_action, hd, mul_pow, ← pow_mul,
    mul_mul_mul_comm (denom A z ^ 12) (Δ z), ← pow_add]
  exact mul_div_mul_left _ _ (pow_ne_zero 24 (denom_ne_zero A z))

noncomputable def shrink (z : ℍ) : ℍ :=
  ⟨(z : ℂ) / 11, by simpa using div_pos z.im_pos (by norm_num : (0 : ℝ) < 11)⟩

theorem shrink_limit : Tendsto shrink atImInfty atImInfty := by
  rw [atImInfty, tendsto_comap_iff]
  have h : Tendsto (fun z : ℍ => z.im) atImInfty atTop := tendsto_comap
  simpa [Function.comp_def, shrink, ← coe_im, atImInfty] using
    h.atTop_div_const (by norm_num : (0 : ℝ) < 11)

theorem eta_shrink_limit : Tendsto (fun z : ℍ => etaTrace (shrink z) / Q 11 z)
    atImInfty (𝓝 1) := by
  refine (eta_over_q_limit.comp shrink_limit).congr' (Eventually.of_forall fun z => ?_)
  change etaTrace (shrink z) / Q 1 (shrink z) = _
  have h : Q 1 (shrink z) = Q 11 z := by
    simp [Function.Periodic.qParam, shrink, mul_div_assoc]
  rw [h]

theorem ratio_at_S (f : CuspForm levelElevenGroup 2) (z : ℍ) :
    ratio f (S • z) =
      (11 * (CuspForm.translate f (S : GL (Fin 2) ℝ) z / etaTrace (shrink z))) ^ 12 := by
  have hi : dilate 11 (S • z) = S • shrink z := by
    apply UpperHalfPlane.ext
    rw [modular_S_smul, modular_S_smul]
    norm_num [dilate, shrink, div_eq_mul_inv, mul_inv_rev]
  have hz : 11 * (shrink z : ℂ) = (z : ℂ) := by
    change 11 * ((z : ℂ) / 11) = _
    ring
  have hd : etaTrace (shrink z) ^ 12 = Δ (shrink z) * Δ z := by
    simp only [etaTrace, hz, mul_pow, ← pow_mul, ModularForm.discriminant]
  have hf : CuspForm.translate f (S : GL (Fin 2) ℝ) z =
      f (S • z) * ((z : ℂ) ^ 2)⁻¹ := by
    rw [CuspForm.coe_translate, ← ModularForm.SL_slash, ModularForm.SL_slash_apply]
    simp [zpow_neg]
  rw [ratio_delta, hi, delta_action, delta_action, hf, mul_pow, div_pow, hd]
  rw [denom_S, denom_S]
  simp only [show (shrink z : ℂ) = (z : ℂ) / 11 from rfl, mul_pow,
    div_eq_mul_inv, mul_inv_rev, inv_pow, inv_inv, ← pow_mul]
  ring

theorem ratio_bounded_at_zero (f : CuspForm levelElevenGroup 2) :
    IsBoundedAtImInfty (fun z : ℍ => ratio f (S • z)) := by
  obtain ⟨c, hc⟩ := chart_ratio_limit (N := 11) f S (fun z => etaTrace (shrink z))
    one_ne_zero (by simpa using eta_shrink_limit)
  have ht := ((tendsto_const_nhds (x := (11 : ℂ))).mul hc).pow 12
  exact (ht.congr' (Eventually.of_forall fun z => (ratio_at_S f z).symm)).isBigO_one ℝ

#print axioms ratio_delta
#print axioms ratio_invariant
#print axioms shrink_limit
#print axioms eta_shrink_limit
#print axioms ratio_at_S
#print axioms ratio_bounded_at_zero

end BSD.ElevenA1
