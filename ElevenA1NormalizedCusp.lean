module

public import BSDPrimeCuspCover
public import ElevenA1RatioCharts

/-! Identify every normalized level-eleven cusp form of weight two.
Only the arithmetic realization of the curve is needed in the rank comparison. -/

@[expose] public section

namespace BSD.ElevenA1

open UpperHalfPlane Filter
open scoped Topology

local instance : Fact (Nat.Prime 11) := ⟨by decide⟩

theorem ratio_holomorphic (f : CuspForm levelElevenGroup 2) :
    DifferentiableOn ℂ (ratio f ∘ ofComplex) {z | 0 < z.im} := by
  have hf := UpperHalfPlane.mdifferentiable_iff.mp f.holo'
  let g := fun z : ℂ => ModularForm.eta z ^ 2 * ModularForm.eta (11 * z) ^ 2
  have hpos (z : ℂ) (hz : 0 < z.im) : 0 < ((11 : ℂ) * z).im := by
    simpa using mul_pos (by norm_num : (0 : ℝ) < 11) hz
  have hg : DifferentiableOn ℂ g {z | 0 < z.im} := by
    intro z hz
    have he := ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet hz
    have he' := ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet (hpos z hz)
    have hscale : DifferentiableAt ℂ (fun w : ℂ => 11 * w) z := by fun_prop
    exact ((he.pow 2).mul ((he'.comp z hscale).pow 2)).differentiableWithinAt
  have hn : ∀ z ∈ {z : ℂ | 0 < z.im}, g z ≠ 0 := fun z hz =>
    mul_ne_zero (pow_ne_zero _ (ModularForm.eta_ne_zero hz))
      (pow_ne_zero _ (ModularForm.eta_ne_zero (hpos z hz)))
  refine ((hf.div hg hn).pow 12).congr ?_
  intro z hz
  simp [ratio, etaTrace, g, ofComplex_apply_of_im_pos hz]

/-- The modularity and all cusp bounds of the powered ratio are proved here. -/
noncomputable def ratioForm (f : CuspForm levelElevenGroup 2)
    (hOne : (qExpansion 1 f).coeff 1 = 1) : ModularForm levelElevenGroup 0 :=
  BSD.primeWeightZero 11 (ratio f) (fun _ h => ratio_invariant f h)
    (ratio_holomorphic f) (ratio_power_bounded_at_infinity f hOne 12)
    (ratio_bounded_at_zero f)

/-- No sample, error estimate, or Hecke relation is required. -/
theorem level11_eq_eta_of_normalized_cusp (f : CuspForm levelElevenGroup 2)
    (hOne : (qExpansion 1 f).coeff 1 = 1) (z : ℍ) :
    f z = etaTrace z :=
  eq_eta_of_weight_zero f hOne (ratioForm f hOne) (fun _ => rfl) z

theorem normalized_cusp_coefficients (f : CuspForm levelElevenGroup 2)
    (hOne : (qExpansion 1 f).coeff 1 = 1) (n : ℕ) :
    (qExpansion 1 f).coeff n = PowerSeries.coeff n (formalEtaEleven : PowerSeries ℂ) :=
  coefficients_of_cusp_samples f (l := atImInfty) (u := id) tendsto_id
    (Eventually.of_forall (level11_eq_eta_of_normalized_cusp f hOne)) n

theorem normalized_cusp_coeff_eleven (f : CuspForm levelElevenGroup 2)
    (hOne : (qExpansion 1 f).coeff 1 = 1) : (qExpansion 1 f).coeff 11 = 1 :=
  (normalized_cusp_coefficients f hOne 11).trans formalEtaEleven_coeff_eleven

/-- The arithmetic inputs are explicit. No eta identity is assumed. -/
theorem rank_eq_of_normalized_hecke (f : CuspForm levelElevenGroup 2)
    (a : ℕ → ℂ) (ha : ∀ n, a n = (qExpansion 1 f).coeff n)
    (hOne : a 1 = 1)
    (hMul : ∀ m n : ℕ, m.Coprime n → a (m * n) = a m * a n)
    (hPrime : ∀ (p : ℕ) [NeZero p], GoodPrime p → a p = (pointTrace p : ℂ))
    (hGood : ∀ (p : ℕ), GoodPrime p → ∀ j : ℕ,
      a (p ^ (j + 2)) = a p * a (p ^ (j + 1)) - (p : ℂ) * a (p ^ j))
    (hBad : ∀ j : ℕ, a (11 ^ (j + 2)) = a 11 * a (11 ^ (j + 1))) :
    ∃ A : ℂ → ℂ, Differentiable ℂ A ∧
      (∀ s : ℂ, 2 < s.re → A s = (model ℚ).LSeries s) ∧
      analyticOrderAt A 1 = (Module.finrank ℤ RationalPoints : ℕ∞) := by
  have hn := (ha 1).symm.trans hOne
  exact rank_eq_of_weight_zero_and_hecke f hn (ratioForm f hn) (fun _ => rfl)
    a ha hMul hPrime hGood hBad

#print axioms ratio_holomorphic
#print axioms ratioForm
#print axioms level11_eq_eta_of_normalized_cusp
#print axioms normalized_cusp_coefficients
#print axioms normalized_cusp_coeff_eleven
#print axioms rank_eq_of_normalized_hecke

end BSD.ElevenA1
