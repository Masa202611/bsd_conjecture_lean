module

public import BSDOneSample
public import ElevenA1CuspRecovery

/-! A conditional certificate for the bad-prime coefficient from one value. -/

@[expose] public section

namespace BSD.ElevenA1

open UpperHalfPlane PowerSeries

/-- Base change of the diagonal product gives integral coefficients in
every degree, without any assumption on the newform. -/
theorem eta_coeff_integral (j : ℕ) :
    coeff j (formalEtaEleven : PowerSeries ℂ) =
      ((coeff j (formalEtaEleven : PowerSeries ℤ) : ℤ) : ℂ) := by
  let ι := Int.castRingHom ℂ
  change _ = ι (coeff j (formalEtaEleven : PowerSeries ℤ))
  simp only [formalEtaEleven, PowerSeries.coeff_mk]
  rw [← PowerSeries.coeff_map]
  simp only [etaBlock, map_prod, map_mul, map_sub, map_one, map_pow, PowerSeries.map_X]

private theorem int_gap {z : ℂ} (hz : z ≠ 0) (k : ℤ) (hk : z = k) :
    (1 : ℝ) ≤ ‖z‖ := by
  have h : k ≠ 0 := by
    intro he
    exact hz (by rw [hk, he, Int.cast_zero])
  rw [hk, Complex.norm_intCast, ← Int.cast_abs]
  exact_mod_cast (show (1 : ℤ) ≤ |k| from Int.add_one_le_of_lt (abs_pos.mpr h))

local notation "Q" => Function.Periodic.qParam

/-- The input bound is on the difference of the two expansions.
It must be supplied independently of the coefficient being recovered. -/
theorem coeff_eleven_of_one_sample (f : CuspForm levelElevenGroup 2) (τ : ℍ)
    {R C U : ℝ} (hq : ‖Q 1 τ‖ < R) (hr : R ≤ 1)
    (hi : ∀ j ≤ 11, ∃ k : ℤ, (qExpansion 1 f).coeff j = (k : ℂ))
    (hc : ∀ j, ‖(qExpansion 1 f).coeff j - coeff j (formalEtaEleven : PowerSeries ℂ)‖ *
      R ^ j ≤ C)
    (hu : ‖f τ - etaTrace τ‖ ≤ U)
    (cert : U / ‖Q 1 τ‖ ^ 11 + C / R ^ 11 * (‖Q 1 τ‖ / (R - ‖Q 1 τ‖)) < 1) :
    (qExpansion 1 f).coeff 11 = 1 := by
  have hw : (1 : ℝ) ∈ levelElevenGroup.strictPeriods := by
    rw [← CongruenceSubgroup.strictWidthInfty_Gamma0 11]
    exact levelElevenGroup.strictWidthInfty_mem_strictPeriods
  let d := fun j => (qExpansion 1 f).coeff j - coeff j (formalEtaEleven : PowerSeries ℂ)
  have hs : HasSum (fun j => d j * Q 1 τ ^ j) (f τ - etaTrace τ) := by
    simp only [d, sub_mul]
    exact (ModularForm.hasSum_qExpansion (Γ := levelElevenGroup) f one_pos hw τ).sub
      (formalEtaEleven_hasSum τ.im_pos)
  have hd (j : ℕ) (hj : j ≤ 11) (hne : d j ≠ 0) : 1 ≤ ‖d j‖ := by
    obtain ⟨k, hk⟩ := hi j hj
    apply int_gap hne (k - coeff j (formalEtaEleven : PowerSeries ℤ))
    rw [Int.cast_sub]
    exact congrArg₂ (· - ·) hk (eta_coeff_integral j)
  have he := BSD.coeff_prefix_of_endpoint 11 (norm_pos_iff.mpr (Function.Periodic.qParam_ne_zero _))
    hq hr hs hu hc hd cert 11 le_rfl
  exact (sub_eq_zero.mp he).trans formalEtaEleven_coeff_eleven

#print axioms eta_coeff_integral
#print axioms coeff_eleven_of_one_sample

end BSD.ElevenA1
