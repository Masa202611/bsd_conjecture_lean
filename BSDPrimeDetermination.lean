module

public import BSDPrimeComparison
import Mathlib.Tactic.FieldSimp

/-! A finite coefficient test for weight-two cusp forms at prime level p ≥ 7. -/

@[expose] public section
namespace BSD

open Filter UpperHalfPlane
open scoped Topology
local notation "Q" => Function.Periodic.qParam

variable {p : ℕ} [Fact p.Prime]

theorem comparison_limit_zero (f : CuspForm (gammaLevel p) 2)
    {a b m : ℕ} (h : a+p*b < 6*(a+b)*m) {c : ℂ}
    (hf : Tendsto (fun z : ℍ => f z / Q 1 z ^ m) atImInfty (𝓝 c)) :
    Tendsto (comparison f a b) atImInfty (𝓝 0) := by
  let k := 6*(a+b)*m - (a+p*b)
  have hk : k ≠ 0 := Nat.sub_ne_zero_of_lt h
  have ht := ((hf.pow (6*(a+b))).mul
    ((qParam_tendsto_atImInfty (h := 1) one_pos).pow k)).div
    (deltaWeight_limit p a b) one_ne_zero
  rw [zero_pow hk, mul_zero, zero_div] at ht
  refine ht.congr' (Eventually.of_forall fun z => ?_)
  have hq : Q 1 z ≠ 0 := Function.Periodic.qParam_ne_zero _
  have he : m*(6*(a+b)) = k+(a+p*b) := by
    rw [Nat.mul_comm m, Nat.sub_add_cancel h.le]
  change (f z / Q 1 z ^ m) ^ (6*(a+b)) * Q 1 z ^ k /
    (deltaWeight p a b z / Q 1 z ^ (a+p*b)) = comparison f a b z
  rw [comparison, div_pow, ← pow_mul, he, pow_add]
  field_simp

theorem prime_vanishing (hp : 6 ≤ p) (f : CuspForm (gammaLevel p) 2)
    {m : ℕ} (hm : p+1 < 6*(m+1)) {c : ℂ}
    (hf : Tendsto (fun z : ℍ => f z / Q 1 z ^ m) atImInfty (𝓝 c)) (z : ℍ) :
    f z = 0 := by
  let b := p-6
  have he : p = 6+b := by omega
  have hi : 5+p*b < 6*(5+b)*m := by
    calc
      5+p*b = (5+b)*(1+b) := by rw [he]; ring
      _ < (5+b)*(6*m) := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
      _ = 6*(5+b)*m := by ring
  have ht := comparison_limit_zero f hi hf
  let F := primeWeightZero p (comparison f 5 b) (comparison_invariant f 5 b)
    (comparison_holomorphic f 5 b) (ht.isBigO_one ℝ)
    (comparison_at_zero f 5 b (by omega))
  obtain ⟨d, hd⟩ := ModularForm.eq_const_of_weight_zero F
  have eq (w : ℍ) : comparison f 5 b w = d := congrFun hd w
  have hlim : Tendsto (comparison f 5 b) atImInfty (𝓝 d) :=
    tendsto_const_nhds.congr' (Eventually.of_forall fun w => (eq w).symm)
  have hz := (eq z).trans (tendsto_nhds_unique hlim ht)
  by_contra hn
  exact div_ne_zero (pow_ne_zero _ hn) (mul_ne_zero
    (pow_ne_zero _ (ModularForm.discriminant_ne_zero z))
    (pow_ne_zero _ (ModularForm.discriminant_ne_zero (dilate p z)))) hz

theorem prime_determination (hp : 6 ≤ p) (f g : CuspForm (gammaLevel p) 2)
    (agree : ∀ j : ℕ, 0 < j → j ≤ (p-5)/6 →
      (qExpansion 1 f).coeff j = (qExpansion 1 g).coeff j) : f = g := by
  have hw : (1 : ℝ) ∈ (gammaLevel p).strictPeriods := by
    rw [← CongruenceSubgroup.strictWidthInfty_Gamma0 p]
    exact (gammaLevel p).strictWidthInfty_mem_strictPeriods
  let m := (p-5)/6+1
  have hs (z : ℍ) := (ModularForm.hasSum_qExpansion (Γ := gammaLevel p) f one_pos hw z).sub
    (ModularForm.hasSum_qExpansion (Γ := gammaLevel p) g one_pos hw z)
  have ht := cusp_residual_limit (h := 1) one_pos (f := fun z => (f-g) z)
    (a := fun j => (qExpansion 1 f).coeff j - (qExpansion 1 g).coeff j)
    (fun z => by simpa only [sub_mul] using! hs z) m (by
      intro j hj
      apply sub_eq_zero.mpr
      by_cases h : j = 0
      · rw [h, CuspFormClass.qExpansion_coeff_zero f one_pos hw,
          CuspFormClass.qExpansion_coeff_zero g one_pos hw]
      · exact agree j (by omega) (by omega))
  ext z
  exact sub_eq_zero.mp (prime_vanishing hp (f-g) (m := m) (by omega) ht z)

#print axioms comparison_limit_zero
#print axioms prime_vanishing
#print axioms prime_determination

end BSD
