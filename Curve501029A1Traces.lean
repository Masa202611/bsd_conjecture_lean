module

public import BSDTraceSeparation
import Mathlib.Tactic.NormNum

/-! The first separating coefficient for levels 389 and 501029. -/

@[expose] public section
namespace BSD

open UpperHalfPlane

set_option maxRecDepth 4096 in
theorem prime501029 : Nat.Prime 501029 := by
  refine Nat.prime_def_le_sqrt.mpr ⟨by decide, ?_⟩
  intro m hm hl
  rw [show Nat.sqrt 501029 = 707 from (Nat.eq_sqrt.mpr (by decide)).symm] at hl
  have h : ∀ j : Fin 708, 2 ≤ j.val → ¬ j.val ∣ 501029 := by decide +kernel
  exact h ⟨m, Nat.lt_succ_of_le hl⟩ hm

namespace Curve501029A1

theorem exact_level {N : ℕ} (hs : Squarefree N)
    (supp : ∀ p : ℕ, p.Prime → (p ∣ N ↔ (p : ℤ) ∣ (model ℤ).Δ)) : N = 501029 := by
  have hp := prime501029
  have he : N.primeFactors = {501029} := by
    ext p
    rw [Nat.mem_primeFactors, Finset.mem_singleton]
    constructor
    · rintro ⟨hq, hd, _⟩
      have hi := (supp p hq).mp hd
      rw [discriminant] at hi
      exact (Nat.prime_dvd_prime_iff_eq hq hp).mp (by exact_mod_cast hi)
    · rintro rfl
      exact ⟨hp, (supp _ hp).mpr (by rw [discriminant]; decide), hs.ne_zero⟩
  rw [← Nat.prod_primeFactors_of_squarefree hs, he, Finset.prod_singleton]

private theorem smooth_small {p d : ℕ} [Fact p.Prime] (hp : p ≤ 13)
    (hd : d.Prime) (hl : 13 < d) (W : WeierstrassCurve ℤ) (he : W.Δ = d) :
    (W.map (Int.castRingHom (ZMod p))).Δ ≠ 0 := by
  rw [WeierstrassCurve.map_Δ, he, Int.coe_castRingHom]
  intro h
  have hh := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp h
  have hpd : p ∣ d := by exact_mod_cast hh
  exact (hp.trans_lt hl).ne ((Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) hd).mp hpd)

theorem small_trace_pair (p : ℕ) [Fact p.Prime] (hp : p ≤ 13) :
    traceAt (Curve389A1.model ℤ) p = (p : ℂ) - affineCount p (-2) 0 ∧
    traceAt (model ℤ) p = (p : ℂ) - affineCount p (-72) 210 := by
  exact ⟨trace_from_count (-2) 0 p
    (smooth_small hp prime389 (by decide) _ Curve389A1.discriminant),
    trace_from_count (-72) 210 p
    (smooth_small hp prime501029 (by decide) _ discriminant)⟩

theorem traces_at_thirteen :
    traceAt (Curve389A1.model ℤ) 13 = -3 ∧ traceAt (model ℤ) 13 = -5 := by
  let _ : Fact (Nat.Prime 13) := ⟨by decide⟩
  obtain ⟨h,g⟩ := small_trace_pair 13 le_rfl
  rw [h,g,pair_counts.2.1,pair_counts.2.2]
  norm_num

/-- The forms here are supplied by exact-level witnesses. The finite
field computations above do not require either modularity witness. -/
theorem first_difference (h : ExactLevelData (Curve389A1.model ℤ))
    (h' : ExactLevelData (model ℤ)) :
    ∃ (f : CuspForm (gammaLevel 389) 2) (g : CuspForm (gammaLevel 501029) 2),
      TraceAgreement (Curve389A1.model ℤ) f ∧ TraceAgreement (model ℤ) g ∧
      (∀ n : ℕ, 0 < n → n ≤ 12 → (qExpansion 1 f).coeff n = (qExpansion 1 g).coeff n) ∧
      (qExpansion 1 f).coeff 13 = -3 ∧ (qExpansion 1 g).coeff 13 = -5 := by
  obtain ⟨f,hf,tf⟩ := exact_prime_form prime389 Curve389A1.exact_level h
  obtain ⟨g,hg,tg⟩ := exact_prime_form prime501029 exact_level h'
  have hg' : GoodHecke 389 (fun n => (qExpansion 1 g).coeff n) :=
    ⟨hg.1, hg.2.1, fun q hq hl => hg.2.2 q hq (by omega)⟩
  refine ⟨f,g,tf,tg,finite_hecke_coefficients (p := 389) (B := 12)
    (by decide) hf hg' ?_, (tf 13 (by decide) (by decide)).trans traces_at_thirteen.1,
    (tg 13 (by decide) (by decide)).trans traces_at_thirteen.2⟩
  intro p hp hl
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨ha,hb⟩ := small_trace_pair p (by omega)
  rw [tf p hp (by omega), tg p hp (by omega), ha, hb, pair_counts.1 p ⟨hp⟩ hl]

end Curve501029A1

#print axioms prime501029
#print axioms Curve501029A1.exact_level
#print axioms Curve501029A1.small_trace_pair
#print axioms Curve501029A1.traces_at_thirteen
#print axioms Curve501029A1.first_difference

end BSD
