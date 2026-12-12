module

public import BSDWeightedBounds
public import BSDPrimeCuspCover
import Mathlib.Tactic.FieldSimp

/-! Weight-two comparison at a prime level with a variable discriminant denominator. -/

@[expose] public section
namespace BSD

open UpperHalfPlane Filter ModularGroup
open scoped MatrixGroups Topology
local notation "Q" => Function.Periodic.qParam
local notation "Δ" => ModularForm.discriminant

variable {p : ℕ} [NeZero p] (f : CuspForm (gammaLevel p) 2) (a b : ℕ)

noncomputable def comparison (z : ℍ) : ℂ :=
  f z ^ (6*(a+b)) / deltaWeight p a b z

theorem comparison_invariant (A : SL(2, ℤ)) (ha : A ∈ CongruenceSubgroup.Gamma0 p) (z : ℍ) :
    comparison f a b (A • z) = comparison f a b z := by
  have hf : f (A • z) = denom A z ^ 2 * f z := by
    simpa only [zpow_ofNat] using! SlashInvariantForm.slash_action_eqn'' f
      (show (A : GL (Fin 2) ℝ) ∈ gammaLevel p from ⟨A, ha, rfl⟩) z
  have hd : Δ (A • z) = denom A z ^ 12 * Δ z := by
    simpa only [CuspForm.coe_discriminant, zpow_ofNat] using!
      SlashInvariantForm.slash_action_eqn'' CuspForm.discriminant
        (show (A : GL (Fin 2) ℝ) ∈ 𝒮ℒ from ⟨A, rfl⟩) z
  have he : Δ (dilate p (A • z)) = denom A z ^ 12 * Δ (dilate p z) := by
    simpa only [CuspForm.coe_discriminant, zpow_ofNat] using!
      scaled_transform ha CuspForm.discriminant z
  unfold comparison deltaWeight
  rw [hf, hd, he, mul_pow, mul_pow, mul_pow, mul_mul_mul_comm
    ((denom A z ^ 12) ^ a) (Δ z ^ a), ← pow_add, ← pow_mul, ← pow_mul,
    ← Nat.mul_assoc]
  exact mul_div_mul_left _ _ (pow_ne_zero _ (denom_ne_zero A z))

theorem comparison_holomorphic :
    DifferentiableOn ℂ (comparison f a b ∘ ofComplex) {z | 0 < z.im} := by
  have hf := UpperHalfPlane.mdifferentiable_iff.mp f.holo'
  let g := fun z : ℂ => (ModularForm.eta z ^ 24) ^ a *
    (ModularForm.eta (p * z) ^ 24) ^ b
  have hpos (z : ℂ) (hz : 0 < z.im) : 0 < ((p : ℂ) * z).im := by
    simpa using mul_pos (Nat.cast_pos.mpr (NeZero.pos p) : (0 : ℝ) < p) hz
  have hg : DifferentiableOn ℂ g {z | 0 < z.im} := by
    intro z hz
    have he := ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet hz
    have he' := ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet (hpos z hz)
    have hs : DifferentiableAt ℂ (fun w : ℂ => p * w) z := by fun_prop
    exact (((he.pow 24).pow a).mul (((he'.comp z hs).pow 24).pow b)).differentiableWithinAt
  have hn : ∀ z ∈ {z : ℂ | 0 < z.im}, g z ≠ 0 := fun z hz =>
    mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ (ModularForm.eta_ne_zero hz)))
      (pow_ne_zero _ (pow_ne_zero _ (ModularForm.eta_ne_zero (hpos z hz))))
  refine ((hf.pow (6*(a+b))).div hg hn).congr ?_
  intro z hz
  simp [comparison, deltaWeight, ModularForm.discriminant, g, dilate, ofComplex_apply_of_im_pos hz]

theorem comparison_at_zero (h : p*a+b ≤ 6*(a+b)) :
    IsBoundedAtImInfty (fun z : ℍ => comparison f a b (S • z)) := by
  have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne p
  obtain ⟨c, hc⟩ := cusp_chart_leading_limit f S
  let t := fun z : ℍ => CuspForm.translate f (S : GL (Fin 2) ℝ) (dilate p z)
  have ht : Tendsto (fun z : ℍ => t z / Q 1 z) atImInfty (𝓝 c) := by
    refine (hc.comp (dilate_tendsto p)).congr' (Eventually.of_forall fun z => ?_)
    have hq : Q p (dilate p z) = Q 1 z := by
      unfold Function.Periodic.qParam
      congr 1
      simp only [dilate, Complex.ofReal_natCast, Complex.ofReal_one]
      field_simp
    simp only [Function.comp_apply, hq, t]
  have ht' := (tendsto_const_nhds (x := ((p : ℂ) ^ 12) ^ b)).mul (ht.pow (6*(a+b)))
  simp only [div_pow, ← mul_div_assoc] at ht'
  have hb := weighted_bound (p := p) (a := b) (b := a)
    (F := fun z => ((p : ℂ) ^ 12) ^ b * t z ^ (6*(a+b))) ht' (by omega)
  have eq (z : ℍ) : comparison f a b (S • dilate p z) =
      ((p : ℂ) ^ 12) ^ b * t z ^ (6*(a+b)) / deltaWeight p b a z := by
    have hf : t z = f (S • dilate p z) * ((dilate p z : ℂ) ^ 2)⁻¹ := by
      unfold t
      rw [CuspForm.coe_translate, ← ModularForm.SL_slash, ModularForm.SL_slash_apply]
      simp [zpow_neg]
    rw [comparison, deltaWeight_inversion, hf, mul_pow, inv_pow,
      ← pow_mul _ 2 (6*(a+b)), ← Nat.mul_assoc, show 2*6 = 12 from rfl,
      pow_mul _ 12 (a+b), pow_add]
    have he : ((dilate p z : ℂ) ^ 12) ^ b = ((p : ℂ) ^ 12) ^ b * ((z : ℂ) ^ 12) ^ b := by
      simp only [dilate, mul_pow]
    rw [he]
    field_simp
  obtain ⟨M,y,hy⟩ := isBoundedAtImInfty_iff.mp hb
  refine isBoundedAtImInfty_iff.mpr ⟨M, p*y, fun z hz => ?_⟩
  have hp : (0 : ℝ) < p := Nat.cast_pos.mpr (NeZero.pos p)
  let w : ℍ := ⟨(z : ℂ) / p, by simpa using div_pos z.im_pos hp⟩
  have hw : dilate p w = z := by
    apply UpperHalfPlane.ext
    change (p : ℂ) * ((z : ℂ) / p) = (z : ℂ)
    field_simp
  rw [← hw, eq]
  apply hy
  simpa [w, ← coe_im] using (le_div_iff₀ hp).mpr (by rwa [mul_comm])

#print axioms comparison_invariant
#print axioms comparison_holomorphic
#print axioms comparison_at_zero

end BSD
