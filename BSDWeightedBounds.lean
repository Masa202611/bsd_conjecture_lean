module

public import BSDWeightedDelta
import Mathlib.Tactic.FieldSimp

/-! Two cusp estimates from upper bounds on the orders required by the denominator. -/

@[expose] public section
namespace BSD

open Filter UpperHalfPlane ModularGroup
open scoped Topology
local notation "Q" => Function.Periodic.qParam

theorem weighted_bound {p : ℕ} [NeZero p] {a b m : ℕ}
    {F : ℍ → ℂ} {c : ℂ}
    (hf : Tendsto (fun z : ℍ => F z / Q 1 z ^ m) atImInfty (𝓝 c))
    (hm : a+p*b ≤ m) :
    IsBoundedAtImInfty (fun z => F z / deltaWeight p a b z) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  have ht := (hf.mul ((qParam_tendsto_atImInfty (h := 1) one_pos).pow k)).div
    (deltaWeight_limit p a b) one_ne_zero
  refine (ht.congr' (Eventually.of_forall fun z => ?_)).isBigO_one ℝ
  have hq : Q 1 z ≠ 0 := Function.Periodic.qParam_ne_zero _
  change F z / Q 1 z ^ (a+p*b+k) * Q 1 z ^ k /
    (deltaWeight p a b z / Q 1 z ^ (a+p*b)) = F z / deltaWeight p a b z
  rw [pow_add]
  field_simp

noncomputable def factorAtZero (p : ℕ) [NeZero p] (a b : ℕ) (z : ℍ) : ℂ :=
  ((dilate p z : ℂ) ^ 12) ^ a * ((z : ℂ) ^ 12) ^ b

theorem both_weighted_bounds {p : ℕ} [NeZero p] {a b m n : ℕ}
    (h : FitsOrders p m n a b) {F : ℍ → ℂ} {c d : ℂ}
    (hinf : Tendsto (fun z : ℍ => F z / Q 1 z ^ (6*(a+b)*m)) atImInfty (𝓝 c))
    (h₀ : Tendsto (fun z : ℍ => (F (S • dilate p z) / factorAtZero p a b z) /
      Q 1 z ^ (6*(a+b)*n)) atImInfty (𝓝 d)) :
    IsBoundedAtImInfty (fun z => F z / deltaWeight p a b z) ∧
    IsBoundedAtImInfty (fun z => F (S • dilate p z) / deltaWeight p a b (S • dilate p z)) := by
  refine ⟨weighted_bound hinf h.2.1, ?_⟩
  have hb := weighted_bound (p := p) (a := b) (b := a)
    (F := fun z => F (S • dilate p z) / factorAtZero p a b z) h₀
    (by rw [Nat.add_comm b]; exact h.2.2)
  simpa only [deltaWeight_inversion, factorAtZero, div_eq_mul_inv, mul_inv, mul_assoc] using hb

#print axioms weighted_bound
#print axioms both_weighted_bounds

end BSD
