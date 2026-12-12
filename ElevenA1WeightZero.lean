module

public import ElevenA1CuspRecovery
public import ElevenA1EtaIdentity
public import Mathlib.NumberTheory.ModularForms.NormTrace

/-! Recover a normalized form from modularity of the twelfth power of its ratio.
The existence of the weight-zero form remains an explicit hypothesis. -/

@[expose] public section

namespace BSD.ElevenA1

open Filter UpperHalfPlane
open scoped Topology

local notation "Q" => Function.Periodic.qParam

theorem formalEtaEleven_coeff_zero :
    PowerSeries.coeff 0 (formalEtaEleven : PowerSeries ℂ) = 0 := by
  simp [formalEtaEleven, etaBlock, PowerSeries.coeff_zero_eq_constantCoeff_apply]

theorem eta_over_q_limit :
    Tendsto (fun z : ℍ => etaTrace z / Q 1 z) atImInfty (𝓝 1) := by
  have hg := BSD.cusp_residual_limit (h := 1) one_pos (f := etaTrace)
    (a := fun j => PowerSeries.coeff j (formalEtaEleven : PowerSeries ℂ))
    (fun τ => formalEtaEleven_hasSum τ.im_pos) 1
    (fun j hj => by rw [Nat.lt_one_iff.mp hj, formalEtaEleven_coeff_zero])
  simpa only [formalEtaEleven_coeff_one, pow_one] using hg

/-- The leading coefficient fixes the branch at infinity. -/
theorem normalized_ratio_limit (f : CuspForm levelElevenGroup 2)
    (hOne : (qExpansion 1 f).coeff 1 = 1) :
    Tendsto (fun z : ℍ => f z / etaTrace z) atImInfty (𝓝 1) := by
  have hw : (1 : ℝ) ∈ levelElevenGroup.strictPeriods := by
    rw [← CongruenceSubgroup.strictWidthInfty_Gamma0 11]
    exact levelElevenGroup.strictWidthInfty_mem_strictPeriods
  have hf := BSD.cusp_residual_limit (h := 1) one_pos (f := fun z => f z)
    (a := fun j => (qExpansion 1 f).coeff j)
    (ModularForm.hasSum_qExpansion (Γ := levelElevenGroup) f one_pos hw) 1
    (fun j hj => by
      rw [Nat.lt_one_iff.mp hj]
      exact CuspFormClass.qExpansion_coeff_zero f one_pos hw)
  rw [hOne] at hf
  simp only [pow_one] at hf
  have h := hf.div eta_over_q_limit one_ne_zero
  rw [div_one] at h
  refine h.congr' (Eventually.of_forall fun z => ?_)
  exact div_div_div_cancel_right₀ (Function.Periodic.qParam_ne_zero _) _ _

theorem ratio_power_bounded_at_infinity (f : CuspForm levelElevenGroup 2)
    (hOne : (qExpansion 1 f).coeff 1 = 1) (n : ℕ) :
    IsBoundedAtImInfty (fun z : ℍ => (f z / etaTrace z) ^ n) :=
  ((normalized_ratio_limit f hOne).pow n).isBigO_one ℝ

/-- If a power of a function is a holomorphic weight-zero modular form,
a limit of one at the cusp fixes the constant for that power. -/
theorem power_eq_one_of_weight_zero {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic]
    (g : ℍ → ℂ) (n : ℕ) (hlim : Tendsto g atImInfty (𝓝 1))
    (F : ModularForm Γ 0) (hF : ∀ z, F z = g z ^ n) :
    ∀ z, g z ^ n = 1 := by
  obtain ⟨c, hc⟩ := ModularForm.eq_const_of_weight_zero F
  have eq (z : ℍ) : g z ^ n = c := (hF z).symm.trans (congrFun hc z)
  have ht := hlim.pow n
  rw [one_pow] at ht
  have hc' : Tendsto (fun z => g z ^ n) atImInfty (𝓝 c) :=
    tendsto_const_nhds.congr' (Eventually.of_forall fun z => (eq z).symm)
  exact fun z => (eq z).trans (tendsto_nhds_unique hc' ht)

/-- The eta comparison follows from a weight-zero certificate for
f^12 / (Delta(z) Delta(11z)). No sample agreement is required. -/
theorem eq_eta_of_weight_zero (f : CuspForm levelElevenGroup 2)
    (hOne : (qExpansion 1 f).coeff 1 = 1)
    (F : ModularForm levelElevenGroup 0)
    (hF : ∀ z : ℍ, F z = (f z / etaTrace z) ^ 12) :
    ∀ z : ℍ, f z = etaTrace z := by
  have hl := normalized_ratio_limit f hOne
  have hp := power_eq_one_of_weight_zero _ _ hl F hF
  have hpow (z : ℍ) : f z ^ 12 =
      ModularForm.eta z ^ 24 * ModularForm.eta (11 * (z : ℂ)) ^ 24 := by
    have h := hp z
    change (f z / etaTrace z) ^ 12 = 1 at h
    rw [div_pow] at h
    have hne : etaTrace z ^ 12 ≠ 0 := by
      intro hz
      rw [hz, div_zero] at h
      exact zero_ne_one h
    have he := (div_eq_iff hne).mp h
    rw [one_mul, etaTrace, mul_pow, ← pow_mul, ← pow_mul] at he
    exact he
  exact fun z => congrFun (BSD.levelEleven_eq_eta_of_discriminant_comparison
    (f := fun z => f z) (ModularFormClass.continuous f) hpow hl) z

/-- A second route to rank comparison, replacing the sample hypothesis
by normalization and the modularity of the powered ratio. -/
theorem rank_eq_of_weight_zero_and_hecke (f : CuspForm levelElevenGroup 2)
    (hOne : (qExpansion 1 f).coeff 1 = 1)
    (F : ModularForm levelElevenGroup 0)
    (hF : ∀ z : ℍ, F z = (f z / etaTrace z) ^ 12)
    (a : ℕ → ℂ) (ha : ∀ n, a n = (qExpansion 1 f).coeff n)
    (hMul : ∀ m n : ℕ, m.Coprime n → a (m * n) = a m * a n)
    (hPrime : ∀ (p : ℕ) [NeZero p], GoodPrime p → a p = (pointTrace p : ℂ))
    (hGood : ∀ (p : ℕ), GoodPrime p → ∀ j : ℕ,
      a (p ^ (j + 2)) = a p * a (p ^ (j + 1)) - (p : ℂ) * a (p ^ j))
    (hBad : ∀ j : ℕ, a (11 ^ (j + 2)) = a 11 * a (11 ^ (j + 1))) :
    ∃ A : ℂ → ℂ, Differentiable ℂ A ∧
      (∀ s : ℂ, 2 < s.re → A s = (model ℚ).LSeries s) ∧
      analyticOrderAt A 1 = (Module.finrank ℤ RationalPoints : ℕ∞) :=
  rank_eq_of_cusp_samples_and_hecke f (l := atImInfty) (u := id) tendsto_id
    (Eventually.of_forall (eq_eta_of_weight_zero f hOne F hF)) a ha hMul hPrime hGood hBad

#print axioms eta_over_q_limit
#print axioms ratio_power_bounded_at_infinity
#print axioms rank_eq_of_weight_zero_and_hecke
#print axioms formalEtaEleven_coeff_zero
#print axioms normalized_ratio_limit
#print axioms power_eq_one_of_weight_zero
#print axioms eq_eta_of_weight_zero

end BSD.ElevenA1
