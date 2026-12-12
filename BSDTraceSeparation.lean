module

public import BSDTraceDetermination
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases

/-! Trace collisions at two distinct prime levels. -/

@[expose] public section
namespace BSD

namespace Curve501029A1

def model (R : Type*) [CommRing R] : WeierstrassCurve R :=
  ⟨0, 1, 1, -72, 210⟩

theorem discriminant : (model ℤ).Δ = 501029 := by
  norm_num [model, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]

end Curve501029A1

def affineCount (p : ℕ) [NeZero p] (a b : ℤ) : ℕ :=
  Fintype.card {xy : ZMod p × ZMod p //
    xy.2 ^ 2 + xy.2 = xy.1 ^ 3 + xy.1 ^ 2 + a * xy.1 + b}

/-- A finite computation on pairs, including characteristic two. -/
theorem trace_from_count (a b : ℤ) (p : ℕ) [Fact p.Prime]
    (h : ((⟨0,1,1,a,b⟩ : WeierstrassCurve ℤ).map (Int.castRingHom (ZMod p))).Δ ≠ 0) :
    traceAt ⟨0,1,1,a,b⟩ p = (p : ℂ) - affineCount p a b := by
  let W := (⟨0,1,1,a,b⟩ : WeierstrassCurve ℤ).map (Int.castRingHom (ZMod p))
  have he (xy : ZMod p × ZMod p) : W.toAffine.Nonsingular xy.1 xy.2 ↔
      xy.2 ^ 2 + xy.2 = xy.1 ^ 3 + xy.1 ^ 2 + a * xy.1 + b := by
    rw [← W.toAffine.equation_iff_nonsingular_of_Δ_ne_zero h, W.toAffine.equation_iff]
    simp [W, WeierstrassCurve.map]
  have hcard : Nat.card W.toAffine.Point = affineCount p a b + 1 := by
    let e := W.toAffine.nonsingularPointEquiv.trans (Equiv.subtypeEquivRight he).optionCongr
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_option]
    rfl
  unfold traceAt
  change (((Nat.card (ZMod p) : ℤ) + 1 - Nat.card W.toAffine.Point : ℤ) : ℂ) = _
  rw [hcard, Nat.card_eq_fintype_card, ZMod.card]
  push_cast
  ring

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem pair_counts :
    (∀ p : ℕ, ∀ _ : Fact p.Prime, p ≤ 12 →
      affineCount p (-2) 0 = affineCount p (-72) 210) ∧
    affineCount 13 (-2) 0 = 16 ∧ affineCount 13 (-72) 210 = 18 := by
  refine ⟨?_, by decide +kernel, by decide +kernel⟩
  intro p hp h
  have hlo := hp.out.two_le
  have hpr := hp.out
  interval_cases p <;> first
    | (exfalso; revert hpr; decide)
    | exact (by decide +kernel : affineCount 2 (-2) 0 = affineCount 2 (-72) 210)
    | exact (by decide +kernel : affineCount 3 (-2) 0 = affineCount 3 (-72) 210)
    | exact (by decide +kernel : affineCount 5 (-2) 0 = affineCount 5 (-72) 210)
    | exact (by decide +kernel : affineCount 7 (-2) 0 = affineCount 7 (-72) 210)
    | exact (by decide +kernel : affineCount 11 (-2) 0 = affineCount 11 (-72) 210)

#print axioms Curve501029A1.discriminant
#print axioms trace_from_count
#print axioms pair_counts

end BSD
