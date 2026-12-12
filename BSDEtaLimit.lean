module

public import ElevenA1EtaCoefficient
public import ElevenA1EtaMellin
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic.Ring

/-! A coefficient limit criterion and its application to Euler products. -/

@[expose] public section

namespace BSD

open PowerSeries Filter
open scoped Topology

/-- Control coefficients at a larger radius to justify passage to the limit. -/
theorem hasSum_of_stable_coefficients (p : ℕ → PowerSeries ℂ) (f : PowerSeries ℂ)
    {q z : ℂ} {R C : ℝ} (hq : ‖q‖ < R)
    (stable : ∀ d, ∀ᶠ n in atTop, coeff d (p n) = coeff d f)
    (bound : ∀ n d, ‖coeff d (p n)‖ * R ^ d ≤ C)
    {v : ℕ → ℂ} (values : ∀ n, HasSum (fun d => coeff d (p n) * q ^ d) (v n))
    (limit : Tendsto v atTop (𝓝 z)) :
    HasSum (fun d => coeff d f * q ^ d) z := by
  have hr := (norm_nonneg q).trans_lt hq
  have hs := (summable_geometric_of_lt_one (div_nonneg (norm_nonneg q) hr.le)
    ((div_lt_one hr).mpr hq)).mul_left C
  have hb (n d : ℕ) : ‖coeff d (p n) * q ^ d‖ ≤ C * (‖q‖ / R) ^ d := by
    rw [norm_mul, norm_pow, div_pow, ← mul_div_assoc, le_div_iff₀ (pow_pos hr d), mul_right_comm]
    exact mul_le_mul_of_nonneg_right (bound n d) (pow_nonneg (norm_nonneg _) _)
  have hs' : Summable (fun d => coeff d f * q ^ d) := by
    refine Summable.of_norm_bounded hs fun d => ?_
    obtain ⟨n, hn⟩ := (stable d).exists
    rw [← hn]
    exact hb n d
  have ht : Tendsto (fun n => ∑' d, coeff d (p n) * q ^ d) atTop
      (𝓝 (∑' d, coeff d f * q ^ d)) := by
    refine tendsto_tsum_of_dominated_convergence hs (fun d => ?_) (Eventually.of_forall hb)
    exact tendsto_const_nhds.congr' ((stable d).mono fun n hn => by rw [← hn])
  simp_rw [fun n => (values n).tsum_eq] at ht
  exact (tendsto_nhds_unique ht limit) ▸ hs'.hasSum

end BSD

namespace BSD.ElevenA1

open PowerSeries Filter
open scoped Topology

private theorem shiftSum {p : PowerSeries ℂ} {q z : ℂ}
    (h : HasSum (fun d => coeff d p * q ^ d) z) (k : ℕ) :
    HasSum (fun d => coeff d (p * X ^ k) * q ^ d) (z * q ^ k) := by
  rw [← hasSum_nat_add_iff' k]
  have he : (∑ d ∈ Finset.range k, coeff d (p * X ^ k) * q ^ d) = 0 := by
    refine Finset.sum_eq_zero fun d hd => ?_
    rw [coeff_mul_X_pow', ite_eq_right (not_le.mpr (Finset.mem_range.mp hd)), zero_mul]
  simpa only [coeff_mul_X_pow, pow_add, ← mul_assoc, he, sub_zero] using h.mul_right (q ^ k)

private theorem stepSum {p : PowerSeries ℂ} {q z : ℂ}
    (h : HasSum (fun d => coeff d p * q ^ d) z) (k : ℕ) :
    HasSum (fun d => coeff d (p * (1 - X ^ k)) * q ^ d) (z * (1 - q ^ k)) := by
  simp only [mul_sub, mul_one, map_sub, sub_mul]
  exact h.sub (shiftSum h k)

private theorem stepBound {p : PowerSeries ℂ} {R C : ℝ} (hr : 0 ≤ R)
    (h : ∀ d, ‖coeff d p‖ * R ^ d ≤ C) (k d : ℕ) :
    ‖coeff d (p * (1 - X ^ k))‖ * R ^ d ≤ C * (1 + R ^ k) := by
  rw [mul_sub, mul_one, map_sub, coeff_mul_X_pow', mul_add, mul_one]
  refine (mul_le_mul_of_nonneg_right (norm_sub_le _ _) (pow_nonneg hr d)).trans ?_
  rw [add_mul]
  refine add_le_add (h d) ?_
  split
  · next hk =>
      convert mul_le_mul_of_nonneg_right (h (d-k)) (pow_nonneg hr k) using 1
      rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hk]
  · rw [norm_zero, zero_mul]
    exact mul_nonneg ((mul_nonneg (norm_nonneg _) (pow_nonneg hr d)).trans (h d)) (pow_nonneg hr _)


private theorem blockSum {p : PowerSeries ℂ} {q z : ℂ}
    (h : HasSum (fun d => coeff d p * q ^ d) z) (r n : ℕ) :
    HasSum (fun d => coeff d (p * etaBlock r n) * q ^ d)
      (z * (∏ i ∈ Finset.range n, (1 - (q ^ r) ^ (i+1))) ^ 2) := by
  induction n with
  | zero => simpa [etaBlock] using h
  | succ n ih =>
    unfold etaBlock at *
    rw [Finset.prod_range_succ, Finset.prod_range_succ, mul_pow, ← pow_mul q r (n+1)]
    simp only [sq, ← mul_assoc]
    simp only [sq, ← mul_assoc] at ih
    exact stepSum (stepSum ih (r*(n+1))) (r*(n+1))

private theorem blockBound {p : PowerSeries ℂ} {R C : ℝ} (hr : 0 ≤ R)
    (h : ∀ d, ‖coeff d p‖ * R ^ d ≤ C) (r n d : ℕ) :
    ‖coeff d (p * etaBlock r n)‖ * R ^ d ≤
      C * (∏ i ∈ Finset.range n, (1 + (R ^ r) ^ (i+1))) ^ 2 := by
  induction n generalizing d with
  | zero => simpa [etaBlock] using h d
  | succ n ih =>
    unfold etaBlock at *
    rw [Finset.prod_range_succ, Finset.prod_range_succ, mul_pow, ← pow_mul R r (n+1)]
    simp only [sq, ← mul_assoc]
    simp only [sq, ← mul_assoc] at ih
    exact stepBound hr (stepBound hr ih (r*(n+1))) (r*(n+1)) d

private theorem boundedBlocks {R : ℝ} (hr : 0 ≤ R) (hr' : R < 1) :
    ∃ C : ℝ, ∀ n : ℕ, (∏ i ∈ Finset.range n, (1 + R ^ (i+1))) ^ 2 ≤ C := by
  have hm : Multipliable (fun i : ℕ => 1 + R ^ (i+1)) := by
    apply multipliable_one_add_of_summable
    simpa [abs_of_nonneg hr] using (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one hr hr')
  obtain ⟨C, hC⟩ := (hm.hasProd.tendsto_prod_nat.pow 2).bddAbove_range
  exact ⟨C, fun n => hC (Set.mem_range_self n)⟩

/-- Any positive spacing works. The coefficient sequence can be specified
by any family eventually agreeing with the finite products in each degree. -/
theorem hasSum_double_block (r : ℕ) (hr : 0 < r) (f : PowerSeries ℂ)
    (stable : ∀ d, ∀ᶠ n in atTop,
      coeff d (X * etaBlock 1 n * etaBlock r n) = coeff d f)
    {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun d => coeff d f * q ^ d)
      (q * (∏' i : ℕ, (1 - q ^ (i+1))) ^ 2 *
        (∏' i : ℕ, (1 - (q ^ r) ^ (i+1))) ^ 2) := by
  obtain ⟨R, hR, hR'⟩ := exists_between hq
  have h0 := (norm_nonneg _).trans hR.le
  obtain ⟨A, hA⟩ := boundedBlocks h0 hR'
  obtain ⟨B, hB⟩ := boundedBlocks (pow_nonneg h0 r) (pow_lt_one₀ h0 hR' hr.ne')
  have hx : ∀ d : ℕ, ‖coeff d (X : PowerSeries ℂ)‖ * R ^ d ≤ 1 := by
    intro d
    by_cases hd : d = 1
    · simpa [hd] using hR'.le
    · simp [coeff_X, hd]
  have hq' : ‖q ^ r‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hq hr.ne'
  have lim := (tendsto_const_nhds (x := q) |>.mul
    ((ModularForm.multipliable_one_sub_pow hq).hasProd.tendsto_prod_nat.pow 2)).mul
      ((ModularForm.multipliable_one_sub_pow hq').hasProd.tendsto_prod_nat.pow 2)
  refine BSD.hasSum_of_stable_coefficients (fun n => X * etaBlock 1 n * etaBlock r n)
    f (C := A * B) hR stable ?_ ?_ lim
  · intro n d
    refine (blockBound h0 (blockBound h0 hx 1 n) r n d).trans ?_
    rw [one_mul, pow_one]
    exact mul_le_mul (hA n) (hB n) (sq_nonneg _) ((sq_nonneg _).trans (hA n))
  · intro n
    have hX : HasSum (fun d => coeff d (X : PowerSeries ℂ) * q ^ d) q := by
      refine (hasSum_ite_eq (1 : ℕ) q).congr_fun fun d => ?_
      by_cases hd : d = 1 <;> simp [coeff_X, hd]
    simpa only [pow_one] using blockSum (blockSum hX 1 n) r n

#print axioms hasSum_double_block


/-- On the entire upper half-plane the formal coefficients sum to the
analytic eta product. No modularity or newform hypothesis enters here. -/
theorem formalEtaEleven_hasSum {z : ℂ} (hz : 0 < z.im) :
    HasSum (fun d => coeff d (formalEtaEleven : PowerSeries ℂ) *
      Function.Periodic.qParam 1 z ^ d)
      (ModularForm.eta z ^ 2 * ModularForm.eta (11 * z) ^ 2) := by
  have stable : ∀ d, ∀ᶠ n in atTop,
      coeff d (X * etaBlock 1 n * etaBlock 11 n) =
        coeff d (formalEtaEleven : PowerSeries ℂ) := by
    intro d
    filter_upwards [eventually_ge_atTop d] with n hn
    rw [formalEtaEleven_stable d n n hn hn, mul_comm X, mul_right_comm]
  have hq := Function.Periodic.norm_qParam_lt_one (h := 1) (by norm_num) hz
  have hscale : Function.Periodic.qParam 1 (11 * z) =
      Function.Periodic.qParam 1 z ^ 11 := by
    simp only [Function.Periodic.qParam, ← Complex.exp_natCast_mul]
    congr 1
    push_cast
    ring
  have hp : Function.Periodic.qParam 24 z ^ 2 *
      Function.Periodic.qParam 24 (11 * z) ^ 2 = Function.Periodic.qParam 1 z := by
    simp only [Function.Periodic.qParam, ← Complex.exp_natCast_mul, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp only [ModularForm.eta, ModularForm.eta_q, hscale, mul_pow]
  rw [mul_mul_mul_comm, hp, ← mul_assoc]
  exact hasSum_double_block 11 (by decide) _ stable hq

#print axioms formalEtaEleven_hasSum

#print axioms BSD.hasSum_of_stable_coefficients

end BSD.ElevenA1
