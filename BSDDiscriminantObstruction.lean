module

public import ElevenA1RatioCharts
import Mathlib.Analysis.Asymptotics.Lemmas

/-! The level-eleven discriminant comparison has a sharp obstruction
when the denominator vanishes to higher order than the numerator. -/

@[expose] public section

namespace BSD

open Filter UpperHalfPlane Asymptotics
open scoped Topology

local notation "Q" => Function.Periodic.qParam
local notation "Δ" => ModularForm.discriminant

theorem dilate_tendsto (N : ℕ) [NeZero N] :
    Tendsto (dilate N) atImInfty atImInfty := by
  rw [atImInfty, tendsto_comap_iff]
  have h : Tendsto (fun z : ℍ => z.im) atImInfty atTop := tendsto_comap
  simpa [Function.comp_def, dilate, ← coe_im, atImInfty] using
    h.const_mul_atTop (Nat.cast_pos.mpr (NeZero.pos N) : (0 : ℝ) < N)

theorem delta_pair_leading_limit (N : ℕ) [NeZero N] :
    Tendsto (fun z : ℍ => Δ z * Δ (dilate N z) / Q 1 z ^ (N+1)) atImInfty (𝓝 1) := by
  have h := ModularForm.tendsto_atImInfty_tprod_one_sub_eta_q_pow
  have ht := h.mul (h.comp (dilate_tendsto N))
  rw [one_mul] at ht
  refine ht.congr' (Eventually.of_forall fun z => ?_)
  have hq : Q 1 (dilate N z) = Q 1 z ^ N := by
    simp only [Function.Periodic.qParam, dilate, ← Complex.exp_natCast_mul]
    congr 1
    ring
  simp only [Function.comp_apply]
  rw [ModularForm.discriminant_eq_q_prod, ModularForm.discriminant_eq_q_prod, hq,
    pow_succ _ N, eq_div_iff (mul_ne_zero (pow_ne_zero _ (Function.Periodic.qParam_ne_zero _))
      (Function.Periodic.qParam_ne_zero _))]
  ac_rfl

theorem no_bounded_ratio_of_order_gap {F D : ℍ → ℂ} {m n : ℕ}
    (hm : m < n)
    (hf : Tendsto (fun z : ℍ => F z / Q 1 z ^ m) atImInfty (𝓝 1))
    (hd : Tendsto (fun z : ℍ => D z / Q 1 z ^ n) atImInfty (𝓝 1))
    (hne : ∀ z, D z ≠ 0) :
    ¬ IsBoundedAtImInfty (fun z => F z / D z) := by
  intro hb
  have hb' : (fun z => F z / D z) =O[atImInfty] (1 : ℍ → ℝ) := hb
  have ht := (qParam_tendsto_atImInfty (h := 1) one_pos).pow (n-m)
  rw [zero_pow (Nat.sub_ne_zero_of_lt hm)] at ht
  have hsmall := hd.mul ht
  rw [mul_zero] at hsmall
  let g := fun z : ℍ => D z / Q 1 z ^ n * Q 1 z ^ (n-m)
  have hg : Tendsto g atImInfty (𝓝 0) := hsmall
  have hzero := (hb'.mul (isBigO_refl g atImInfty).norm_right).trans_tendsto
    (by simpa only [Pi.one_apply, one_mul, norm_zero] using hg.norm)
  have hzero' : Tendsto (fun z : ℍ => F z / Q 1 z ^ m) atImInfty (𝓝 0) := by
    refine hzero.congr' (Eventually.of_forall fun z => ?_)
    have hq : Q 1 z ≠ 0 := Function.Periodic.qParam_ne_zero _
    change F z / D z * (D z / Q 1 z ^ n * Q 1 z ^ (n-m)) = _
    rw [show Q 1 z ^ n = Q 1 z ^ (n-m) * Q 1 z ^ m by
      rw [← pow_add, Nat.sub_add_cancel hm.le]]
    field_simp [hne z]
  exact one_ne_zero (tendsto_nhds_unique hf hzero')

theorem discriminant_ratio_unbounded {N : ℕ} [NeZero N] (hN : 11 < N)
    {f : ℍ → ℂ} (hf : Tendsto (fun z : ℍ => f z / Q 1 z) atImInfty (𝓝 1)) :
    ¬ IsBoundedAtImInfty (fun z => f z ^ 12 / (Δ z * Δ (dilate N z))) := by
  have h := hf.pow 12
  simp only [div_pow, one_pow] at h
  exact no_bounded_ratio_of_order_gap (F := fun z => f z ^ 12)
    (D := fun z => Δ z * Δ (dilate N z)) (m := 12) (n := N+1) (by omega)
    h (delta_pair_leading_limit N) (fun z => mul_ne_zero
      (ModularForm.discriminant_ne_zero z) (ModularForm.discriminant_ne_zero _))

#print axioms dilate_tendsto
#print axioms delta_pair_leading_limit
#print axioms no_bounded_ratio_of_order_gap
#print axioms discriminant_ratio_unbounded

end BSD
