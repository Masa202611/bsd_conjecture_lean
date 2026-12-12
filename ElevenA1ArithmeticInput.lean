module

public import ElevenA1NormalizedCusp
public import ElevenA1ConductorWitness

/-! A local specification of the exact-level arithmetic input.
This file does not import or assume an external proof as an axiom. -/

@[expose] public section

namespace BSD

open UpperHalfPlane WeierstrassCurve

/-- The level and point-count statements needed from semistable modularity.
The arithmetic input is parameterized by the integral model. -/
def ExactLevelData (W : WeierstrassCurve ℤ) : Prop :=
  ∃ N : ℕ, Squarefree N ∧ (∀ p : ℕ, p.Prime → (p ∣ N ↔ (p : ℤ) ∣ W.Δ)) ∧
    ∃ f : CuspForm (gammaLevel N) 2,
    let a := fun n => (qExpansion 1 f).coeff n
    a 1 = 1 ∧
    (∀ m n : ℕ, m.Coprime n → a (m*n) = a m * a n) ∧
    (∀ p j : ℕ, p.Prime → ¬ p ∣ N →
      a (p^(j+2)) = a p * a (p^(j+1)) - (p : ℂ) * a (p^j)) ∧
    (∀ p j : ℕ, p.Prime → p ∣ N → a (p^(j+2)) = a p * a (p^(j+1))) ∧
    (∀ p : ℕ, p.Prime → ¬ (p : ℤ) ∣ W.Δ → ¬ p ∣ N →
      a p = (((Nat.card (ZMod p) : ℤ) + 1 -
        (Nat.card (W.map (Int.castRingHom (ZMod p))).toAffine.Point : ℤ) : ℤ) : ℂ))

namespace ElevenA1

theorem semistable_input :
    (model ℤ).Δ ≠ 0 ∧
    ∀ p : ℕ, p.Prime → (p : ℤ) ∣ (model ℤ).Δ → ¬ (p : ℤ) ∣ (model ℤ).c₄ := by
  refine ⟨by rw [discriminant]; decide, ?_⟩
  intro p hp hd
  rw [discriminant, dvd_neg] at hd
  have hn : p ∣ (11 : ℕ)^5 := by exact_mod_cast hd
  have he := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 11)).mp
    (hp.dvd_of_dvd_pow hn)
  subst p
  decide +kernel

theorem reduction_trace {p : ℕ} [NeZero p] (hp : GoodPrime p) :
    (Nat.card (ZMod p) : ℤ) + 1 -
      (Nat.card ((model ℤ).map (Int.castRingHom (ZMod p))).toAffine.Point : ℤ) =
        pointTrace p := by
  let : Fact p.Prime := ⟨hp.1⟩
  let W := model (ZMod p)
  let e := Equiv.subtypeEquivRight (p := fun xy : ZMod p × ZMod p =>
    W.toAffine.Nonsingular xy.1 xy.2) (q := fun xy => homogeneous xy.1 xy.2 1 = 0)
    (fun xy => by
      rw [← W.toAffine.equation_iff_nonsingular_of_Δ_ne_zero hp.2, Affine.equation_iff']
      simp [W, homogeneous])
  rw [map_model, Nat.card_congr (W.toAffine.nonsingularPointEquiv.trans e.optionCongr),
    Nat.card_eq_fintype_card, ZMod.card, Nat.card_eq_fintype_card]
  rfl

/-- One exact-level modularity input suffices. The analytic identification,
the level and the initial coefficient at the bad prime are all derived. -/
theorem rank_eq_of_exact_level (h : ExactLevelData (model ℤ)) :
    ∃ A : ℂ → ℂ, Differentiable ℂ A ∧
      (∀ s : ℂ, 2 < s.re → A s = (model ℚ).LSeries s) ∧
      analyticOrderAt A 1 = (Module.finrank ℤ RationalPoints : ℕ∞) := by
  obtain ⟨N, hs, supp, f, hone, hmul, hg, hb, ht⟩ := h
  have he := exactConductorLevel_eq_eleven hs supp
  subst N
  have hnd (p : ℕ) (hp : GoodPrime p) : ¬ p ∣ 11 := fun hd =>
    (goodPrime_iff_ne_eleven hp.1).mp hp
      ((Nat.prime_dvd_prime_iff_eq hp.1 (by decide : Nat.Prime 11)).mp hd)
  refine rank_eq_of_normalized_hecke f (fun n => (qExpansion 1 f).coeff n)
    (fun _ => rfl) hone hmul ?_ (fun p hp j => hg p j hp.1 (hnd p hp))
    (fun j => hb 11 j (by decide) dvd_rfl)
  intro p _ hp
  exact (ht p hp.1 (fun hd => hnd p hp ((supp p hp.1).mpr hd)) (hnd p hp)).trans
    (congrArg Int.cast (reduction_trace hp))

#print axioms semistable_input
#print axioms reduction_trace
#print axioms rank_eq_of_exact_level

end ElevenA1
end BSD
