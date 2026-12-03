module

public import ElevenA1QProduct
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# The standard infinite product for the level-11 q-expression

Identify the positive real product with Mathlib's unconditional tprod.
Transport the equality along a continuous ring homomorphism so it can
be used with the embedding of the real numbers into the complex numbers.
-/

@[expose] public section

namespace BSD.ElevenA1

open Filter
open scoped BigOperators Topology

/-- Mathlib's net of products over finite sets converges to the positive real product. -/
theorem hasProd_realQProduct {q : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q < 1) :
    HasProd (fun n : ℕ => 1 - q ^ (n + 1)) (realQProduct q) := by
  change Tendsto (fun s : Finset ℕ => ∏ n ∈ s, (1 - q ^ (n + 1))) atTop
    (𝓝 (realQProduct q))
  exact tendsto_atTop_isGLB
    (Finset.prod_anti_set_of_le_one₀
      (fun _ => sub_nonneg.mpr (pow_le_one₀ hq₀ hq₁.le))
      (fun _ => sub_le_self _ (pow_nonneg hq₀ _)))
    (realQProduct_isGLB_finsets hq₀ hq₁)

/-- The value of the unconditional real infinite product. -/
theorem tprod_one_sub_pow_eq_realQProduct {q : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q < 1) :
    (∏' n : ℕ, (1 - q ^ (n + 1))) = realQProduct q :=
  (hasProd_realQProduct hq₀ hq₁).tprod_eq

theorem tprod_one_sub_pow_pos {q : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q < 1) :
    0 < ∏' n : ℕ, (1 - q ^ (n + 1)) := by
  rw [tprod_one_sub_pow_eq_realQProduct hq₀ hq₁]
  exact realQProduct_pos hq₀ hq₁

/-- Transport the real product and its value by a continuous ring homomorphism. -/
theorem hasProd_map_realQProduct {R : Type*} [CommRing R] [TopologicalSpace R]
    (φ : ℝ →+* R) (hφ : Continuous φ) {q : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q < 1) :
    HasProd (fun n : ℕ => 1 - (φ q) ^ (n + 1)) (φ (realQProduct q)) := by
  simpa only [Function.comp_def, map_sub, map_one, map_pow] using
    (hasProd_realQProduct hq₀ hq₁).map φ hφ

/-- Both infinite factors of the normalized level-11 q-expression under the same map. -/
theorem map_levelElevenQProduct_eq_tprod {R : Type*}
    [CommRing R] [TopologicalSpace R] [T2Space R]
    (φ : ℝ →+* R) (hφ : Continuous φ) {q : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q < 1) :
    φ (levelElevenQProduct q) =
      φ q * (∏' n : ℕ, (1 - (φ q) ^ (n + 1))) ^ 2 *
        (∏' n : ℕ, (1 - ((φ q) ^ 11) ^ (n + 1))) ^ 2 := by
  have h1 := (hasProd_map_realQProduct φ hφ hq₀ hq₁).tprod_eq
  have h11 : (∏' n : ℕ, (1 - ((φ q) ^ 11) ^ (n + 1))) = φ (realQProduct (q ^ 11)) := by
    simpa only [map_pow] using
      (hasProd_map_realQProduct φ hφ (pow_nonneg hq₀ 11)
        (pow_lt_one₀ hq₀ hq₁ (by decide : (11 : ℕ) ≠ 0))).tprod_eq
  rw [h1, h11]
  simp only [levelElevenQProduct, map_mul, map_pow]

#print axioms hasProd_realQProduct
#print axioms tprod_one_sub_pow_pos
#print axioms hasProd_map_realQProduct
#print axioms map_levelElevenQProduct_eq_tprod

end BSD.ElevenA1
