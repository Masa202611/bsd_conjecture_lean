module

public import BSDCuspBalance

/-! Paired leading terms in the coordinates z and -1/(p z). -/

@[expose] public section

namespace BSD

open Filter UpperHalfPlane ModularGroup
open scoped Topology MatrixGroups
local notation "Δ" => ModularForm.discriminant
local notation "Q" => Function.Periodic.qParam

theorem delta_scaled_leading (p : ℕ) [NeZero p] :
    Tendsto (fun z : ℍ => Δ (dilate p z) / Q 1 z ^ p) atImInfty (𝓝 1) := by
  have ht := ModularForm.tendsto_atImInfty_tprod_one_sub_eta_q_pow.comp (dilate_tendsto p)
  refine ht.congr' (Eventually.of_forall fun z => ?_)
  have hq : Q 1 (dilate p z) = Q 1 z ^ p := by
    simp only [Function.Periodic.qParam, dilate, ← Complex.exp_natCast_mul]
    congr 1
    ring
  simp only [Function.comp_apply]
  rw [ModularForm.discriminant_eq_q_prod, hq, eq_div_iff
    (pow_ne_zero _ (Function.Periodic.qParam_ne_zero _)), mul_comm]

noncomputable def deltaWeight (p : ℕ) [NeZero p] (a b : ℕ) (z : ℍ) : ℂ :=
  Δ z ^ a * Δ (dilate p z) ^ b

theorem deltaWeight_limit (p : ℕ) [NeZero p] (a b : ℕ) :
    Tendsto (fun z : ℍ => deltaWeight p a b z / Q 1 z ^ (a+p*b)) atImInfty (𝓝 1) := by
  have h : Tendsto (fun z : ℍ => Δ z / Q 1 z ^ 1) atImInfty (𝓝 1) := by
    simpa [dilate] using delta_scaled_leading 1
  simpa only [one_mul, deltaWeight] using
    weighted_leading (q := fun z => Q 1 z) (d := fun z => Δ z)
      (e := fun z => Δ (dilate p z)) h (delta_scaled_leading p) a b

theorem deltaWeight_inversion (p : ℕ) [NeZero p] (a b : ℕ) (z : ℍ) :
    deltaWeight p a b (S • dilate p z) =
      ((dilate p z : ℂ) ^ 12) ^ a * ((z : ℂ) ^ 12) ^ b * deltaWeight p b a z := by
  have hd (w : ℍ) : Δ (S • w) = (w : ℂ) ^ 12 * Δ w := by
    have h := SlashInvariantForm.slash_action_eqn'' CuspForm.discriminant
      (show (S : GL (Fin 2) ℝ) ∈ 𝒮ℒ from ⟨S, rfl⟩) w
    simpa only [CuspForm.coe_discriminant, zpow_ofNat, denom_S] using! h
  have hi : dilate p (S • dilate p z) = S • z := by
    apply UpperHalfPlane.ext
    change (p : ℂ) * ((S • dilate p z : ℍ) : ℂ) = _
    rw [modular_S_smul, modular_S_smul]
    change (p : ℂ) * (-((p : ℂ) * (z : ℂ)))⁻¹ = (-(z : ℂ))⁻¹
    rw [← mul_neg, mul_inv_rev, mul_comm _ (p : ℂ)⁻¹,
      ← mul_assoc, mul_inv_cancel₀ (by exact_mod_cast NeZero.ne p), one_mul]
  simp only [deltaWeight, hi, hd, mul_pow]
  ac_rfl

#print axioms delta_scaled_leading
#print axioms deltaWeight_limit
#print axioms deltaWeight_inversion

end BSD
