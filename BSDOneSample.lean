module

public import BSDObservationMargin
public import BSDEtaLimit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A one-sample certificate for a finite prefix of a complex series. -/

@[expose] public section

namespace BSD

/-- Values and the linear coefficient alone cannot identify a general
polynomial perturbation. The witness differs at any prescribed nonzero
point outside the sample set. -/
theorem finite_samples_collision (s : Finset ℂ) (F : ℂ → ℂ) {w : ℂ}
    (hw : w ≠ 0) (hs : w ∉ s) :
    ∃ G : ℂ → ℂ, (∀ z ∈ s, G z = F z) ∧ G w ≠ F w ∧
      ∃ P : ℂ → ℂ, Differentiable ℂ P ∧ ∀ z, G z = F z + z ^ 2 * P z := by
  let P := fun z : ℂ => ∏ a ∈ s, (z - a)
  refine ⟨fun z => F z + z ^ 2 * P z, ?_, ?_, P, ?_, fun _ => rfl⟩
  · intro z hz
    have h : P z = 0 := Finset.prod_eq_zero hz (sub_self z)
    simp only [h, mul_zero, add_zero]
  · have h : P w ≠ 0 := Finset.prod_ne_zero_iff.mpr fun a ha =>
      sub_ne_zero.mpr (fun e => hs (e.symm ▸ ha))
    exact fun he => mul_ne_zero (pow_ne_zero 2 hw) h (add_eq_left.mp he)
  · unfold P
    fun_prop

/-- Bound the tail after removing the first possibly nonzero term. -/
theorem first_term_tail {d : ℕ → ℂ} {q z : ℂ} {R C : ℝ}
    (hq : ‖q‖ < R) (hs : HasSum (fun j => d j * q ^ j) z)
    (hc : ∀ j, ‖d j‖ * R ^ j ≤ C) (m : ℕ) (hz : ∀ j < m, d j = 0) :
    ‖z - d m * q ^ m‖ ≤ C * (‖q‖ / R) ^ (m+1) * (1 - ‖q‖ / R)⁻¹ := by
  have hr := (norm_nonneg _).trans_lt hq
  have ht := (hasSum_nat_add_iff' (m+1)).mpr hs
  have he : (∑ j ∈ Finset.range m, d j * q ^ j) = 0 :=
    Finset.sum_eq_zero fun j hj => by rw [hz j (Finset.mem_range.mp hj), zero_mul]
  rw [Finset.sum_range_succ, he, zero_add] at ht
  have hg := hasSum_geometric_of_lt_one (div_nonneg (norm_nonneg q) hr.le)
    ((div_lt_one hr).mpr hq)
  refine ht.norm_le_of_bounded (hg.mul_left (C * (‖q‖ / R) ^ (m+1))) fun i => ?_
  rw [mul_assoc C, ← pow_add, Nat.add_comm (m+1) i, norm_mul, norm_pow, div_pow,
    ← mul_div_assoc, le_div_iff₀ (pow_pos hr _), mul_right_comm]
  exact mul_le_mul_of_nonneg_right (hc _) (pow_nonneg (norm_nonneg _) _)

/-- A different stage may have a different separation threshold. -/
theorem coeff_prefix_of_one_sample {d : ℕ → ℂ} {q z : ℂ} {R C U : ℝ} (N : ℕ)
    (δ : ℕ → ℝ) (hq : ‖q‖ < R) (hs : HasSum (fun j => d j * q ^ j) z)
    (hu : ‖z‖ ≤ U) (hc : ∀ j, ‖d j‖ * R ^ j ≤ C)
    (hd : ∀ j ≤ N, d j ≠ 0 → δ j ≤ ‖d j‖)
    (cert : ∀ j ≤ N, U + C * (‖q‖ / R) ^ (j+1) * (1 - ‖q‖ / R)⁻¹ <
      δ j * ‖q‖ ^ j) : ∀ j ≤ N, d j = 0 := by
  refine recover_prefix_of_margin N (fun j => d j = 0) (fun _ : Unit => ‖z‖)
    (fun _ => U) (fun _ j => δ j * ‖q‖ ^ j)
    (fun _ j => C * (‖q‖ / R) ^ (j+1) * (1 - ‖q‖ / R)⁻¹)
    (fun _ => hu) ?_ (fun j hj => ⟨(), cert j hj⟩)
  intro m hm hz hne _
  have ht := first_term_tail hq hs hc m hz
  have hl := mul_le_mul_of_nonneg_right (hd m hm hne) (pow_nonneg (norm_nonneg q) m)
  rw [← norm_pow, ← norm_mul, norm_pow] at hl
  have h := norm_sub_le z (z - d m * q ^ m)
  rw [sub_sub_cancel] at h
  exact hl.trans (h.trans (add_le_add le_rfl ht))

/-- With a uniform gap and R at most one, a single check at N suffices. -/
theorem coeff_prefix_of_endpoint {d : ℕ → ℂ} {q z : ℂ} {R C U δ : ℝ} (N : ℕ)
    (h0 : 0 < ‖q‖) (hq : ‖q‖ < R) (hr : R ≤ 1)
    (hs : HasSum (fun j => d j * q ^ j) z)
    (hu : ‖z‖ ≤ U) (hc : ∀ j, ‖d j‖ * R ^ j ≤ C)
    (hd : ∀ j ≤ N, d j ≠ 0 → δ ≤ ‖d j‖)
    (cert : U / ‖q‖ ^ N + C / R ^ N * (‖q‖ / (R - ‖q‖)) < δ) :
    ∀ j ≤ N, d j = 0 := by
  have hR := h0.trans hq
  have hC : 0 ≤ C := (mul_nonneg (norm_nonneg _) (pow_nonneg hR.le 0)).trans (hc 0)
  have hU := (norm_nonneg _).trans hu
  have hsub := sub_pos.mpr hq
  refine coeff_prefix_of_one_sample N (fun _ => δ) hq hs hu hc hd ?_
  intro j hj
  have hjq := pow_le_pow_of_le_one h0.le (hq.le.trans hr) hj
  have hjR := pow_le_pow_of_le_one hR.le hr hj
  have hsmall : U / ‖q‖ ^ j + C / R ^ j * (‖q‖ / (R - ‖q‖)) < δ :=
    lt_of_le_of_lt (add_le_add (div_le_div_of_nonneg_left hU (pow_pos h0 N) hjq)
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hC (pow_pos hR N) hjR)
        (div_nonneg h0.le hsub.le))) cert
  rw [← div_lt_iff₀ (pow_pos h0 j), add_div]
  have he : C * (‖q‖ / R) ^ (j+1) * (1 - ‖q‖ / R)⁻¹ / ‖q‖ ^ j =
      C / R ^ j * (‖q‖ / (R - ‖q‖)) := by
    rw [pow_succ, div_pow, show 1 - ‖q‖ / R = (R - ‖q‖) / R by field_simp]
    field_simp
  rwa [he]

#print axioms coeff_prefix_of_endpoint
#print axioms finite_samples_collision
#print axioms first_term_tail
#print axioms coeff_prefix_of_one_sample

end BSD
