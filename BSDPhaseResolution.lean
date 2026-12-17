module

public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! A conditional test for a central pair with attenuation r.
The analytic estimate relating observations to this model is a separate input. -/

@[expose] public section
namespace BSD.Phase
open Filter
open scoped Topology

def signal (r : ℝ) (n : ℕ) : ℝ := 2 + 2 * r^n

theorem finite_gap {r : ℝ} (hr : 0 ≤ r) (hu : r ≤ 1) (n : ℕ) :
    0 ≤ 4 - signal r n ∧ 4 - signal r n ≤ 2 * n * (1-r) := by
  have h : 1 - r^n ≤ n * (1-r) := by
    induction n with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, Nat.cast_succ]
      nlinarith [mul_nonneg (sub_nonneg.mpr (pow_le_one₀ hr hu (n := k)))
        (sub_nonneg.mpr hu)]
  unfold signal
  constructor <;> linarith [pow_le_one₀ hr hu (n := n)]

theorem finite_ambiguity (N : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ n ≤ N, |signal r n - 4| < ε := by
  have hp : 0 < 2 * (N : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) N]
  obtain ⟨d,hd,hd'⟩ := exists_between (lt_min (show (0 : ℝ) < 1 by exact one_pos)
    (div_pos he hp))
  have ht := (lt_div_iff₀ hp).mp (lt_min_iff.mp hd').2
  refine ⟨1-d, sub_pos.mpr (lt_min_iff.mp hd').1, by linarith, ?_⟩
  intro n hn
  have h := finite_gap (sub_nonneg.mpr (lt_min_iff.mp hd').1.le)
    (sub_le_self 1 hd.le) n
  rw [abs_sub_comm, abs_of_nonneg h.1]
  have hn' : (n : ℝ) ≤ N := by exact_mod_cast hn
  nlinarith [h.2, mul_le_mul_of_nonneg_right hn' hd.le]

theorem threshold {r : ℝ} (hr : 0 ≤ r) (hu : r ≤ 1) (b : ℕ → ℝ)
    (he : Tendsto (fun n => b n - signal r n) atTop (𝓝 0)) :
    (∃ᶠ n in atTop, 3 < b n) ↔ r = 1 := by
  constructor
  · intro h
    by_contra hn
    have hz := tendsto_pow_atTop_nhds_zero_of_lt_one hr (lt_of_le_of_ne hu hn)
    have ht : Tendsto (signal r) atTop (𝓝 2) := by
      unfold signal
      simpa using
        (tendsto_const_nhds (x := (2 : ℝ))).add (hz.const_mul 2)
    have hb : Tendsto b atTop (𝓝 2) := by simpa [Pi.add_def, Function.comp_def] using he.add ht
    obtain ⟨n,ha,hc⟩ := (h.and_eventually (hb.eventually (gt_mem_nhds
      (show (2 : ℝ) < 3 by norm_num)))).exists
    exact (lt_asymm ha hc)
  · rintro rfl
    apply Eventually.frequently
    filter_upwards [he.eventually (lt_mem_nhds (show (-1 : ℝ) < 0 by norm_num))]
      with n hn
    change -1 < b n - signal 1 n at hn
    simp only [signal, one_pow] at hn
    linarith

#print axioms finite_gap
#print axioms finite_ambiguity
#print axioms threshold

end BSD.Phase
