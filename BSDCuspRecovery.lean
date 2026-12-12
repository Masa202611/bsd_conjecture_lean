module

public import Mathlib.NumberTheory.ModularForms.QExpansion
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-! Recover a finite prefix from a single asymptotic error bound at a cusp. -/

@[expose] public section

namespace BSD

open Filter UpperHalfPlane Function
open scoped Topology

local notation "Q" => Periodic.qParam

/-- Once the lower coefficients vanish, the normalized residual converges
to the next coefficient, along every approach to the cusp. -/
theorem cusp_residual_limit {h : ℝ} (hh : 0 < h) {f : ℍ → ℂ} {a : ℕ → ℂ}
    (ha : ∀ τ : ℍ, HasSum (fun j => a j * Q h τ ^ j) (f τ))
    (n : ℕ) (hz : ∀ j < n, a j = 0) :
    Tendsto (fun τ : ℍ => f τ / Q h τ ^ n) atImInfty (𝓝 (a n)) := by
  have hs (τ : ℍ) : HasSum (fun j => a (j+n) • Q h τ ^ j) (f τ / Q h τ ^ n) := by
    have ht := (hasSum_nat_add_iff' n).mpr (ha τ)
    have he : (∑ j ∈ Finset.range n, a j * Q h τ ^ j) = 0 :=
      Finset.sum_eq_zero fun j hj => by rw [hz j (Finset.mem_range.mp hj), zero_mul]
    rw [he, sub_zero] at ht
    refine (ht.div_const (Q h τ ^ n)).congr_fun fun j => ?_
    rw [smul_eq_mul, pow_add, ← mul_assoc, mul_div_cancel_right₀ _ (pow_ne_zero _ (Periodic.qParam_ne_zero _))]
  simpa only [zero_add] using tendsto_atImInfty_of_hasSum_qExpansion
    (f := fun τ : ℍ => f τ / Q h τ ^ n) (c := fun j => a (j+n)) hh hs

/-- A single little-o error at degree N recovers all coefficients through N.
The sampling filter may be sparse. -/
theorem cusp_prefix_of_residual {h : ℝ} (hh : 0 < h) {f g : ℍ → ℂ} {a b : ℕ → ℂ}
    (ha : ∀ τ : ℍ, HasSum (fun j => a j * Q h τ ^ j) (f τ))
    (hb : ∀ τ : ℍ, HasSum (fun j => b j * Q h τ ^ j) (g τ))
    {ι : Type*} {l : Filter ι} [l.NeBot] {u : ι → ℍ} (hu : Tendsto u l atImInfty)
    (N : ℕ) (he : Tendsto (fun i => (f (u i) - g (u i)) / Q h (u i) ^ N) l (𝓝 0)) :
    ∀ n ≤ N, a n = b n := by
  have hs (τ : ℍ) : HasSum (fun j => (a j - b j) * Q h τ ^ j) (f τ - g τ) := by
    simp only [sub_mul]
    exact (ha τ).sub (hb τ)
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    have ht := (cusp_residual_limit hh (f := fun τ => f τ - g τ)
      (a := fun j => a j - b j) hs n
      (fun j hj => sub_eq_zero.mpr (ih j hj (hj.le.trans hn)))).comp hu
    have hq := ((qParam_tendsto_atImInfty hh).comp hu).pow (N-n)
    have h0 := he.mul hq
    rw [zero_mul] at h0
    apply sub_eq_zero.mp
    refine tendsto_nhds_unique ht (h0.congr' (Eventually.of_forall fun i => ?_))
    change (f (u i) - g (u i)) / Q h (u i) ^ N * Q h (u i) ^ (N-n) =
      (f (u i) - g (u i)) / Q h (u i) ^ n
    rw [div_mul_eq_mul_div, div_eq_div_iff (pow_ne_zero _ (Periodic.qParam_ne_zero _))
      (pow_ne_zero _ (Periodic.qParam_ne_zero _)), mul_assoc, ← pow_add, Nat.sub_add_cancel hn]

/-- The precision threshold is exact, even on a sparse sampling filter. -/
theorem cusp_prefix_iff_residual {h : ℝ} (hh : 0 < h) {f g : ℍ → ℂ} {a b : ℕ → ℂ}
    (ha : ∀ τ : ℍ, HasSum (fun j => a j * Q h τ ^ j) (f τ))
    (hb : ∀ τ : ℍ, HasSum (fun j => b j * Q h τ ^ j) (g τ))
    {ι : Type*} {l : Filter ι} [l.NeBot] {u : ι → ℍ} (hu : Tendsto u l atImInfty)
    (N : ℕ) :
    (∀ n ≤ N, a n = b n) ↔
      Tendsto (fun i => (f (u i) - g (u i)) / Q h (u i) ^ N) l (𝓝 0) := by
  refine ⟨fun hc => ?_, cusp_prefix_of_residual hh ha hb hu N⟩
  have hs (τ : ℍ) : HasSum (fun j => (a j - b j) * Q h τ ^ j) (f τ - g τ) := by
    simp only [sub_mul]
    exact (ha τ).sub (hb τ)
  have ht := (cusp_residual_limit hh (f := fun τ => f τ - g τ)
    (a := fun j => a j - b j) hs N (fun j hj => sub_eq_zero.mpr (hc j hj.le))).comp hu
  rw [hc N le_rfl, sub_self] at ht
  exact ht

#print axioms cusp_prefix_iff_residual
#print axioms cusp_residual_limit
#print axioms cusp_prefix_of_residual

end BSD
