module

public import BSDPrimeHeckeTest
public import ElevenA1ArithmeticInput
public import Curve389A1ExactCentral

/-! A finite comparison with an independently supplied exact-level witness. -/

@[expose] public section
namespace BSD

open UpperHalfPlane

noncomputable def traceAt (W : WeierstrassCurve ℤ) (q : ℕ) : ℂ :=
  (((Nat.card (ZMod q) : ℤ) + 1 -
    (Nat.card (W.map (Int.castRingHom (ZMod q))).toAffine.Point : ℤ) : ℤ) : ℂ)

def TraceAgreement (W : WeierstrassCurve ℤ) {p : ℕ} (f : CuspForm (gammaLevel p) 2) : Prop :=
  ∀ q : ℕ, q.Prime → q ≠ p → (qExpansion 1 f).coeff q = traceAt W q

/-- Two candidates for the same curve coincide even if the trace equations for
the second candidate were checked only up to the comparison bound. -/
theorem trace_determination {p : ℕ} [Fact p.Prime] (hl : 6 ≤ p)
    {W : WeierstrassCurve ℤ} {f g : CuspForm (gammaLevel p) 2}
    (hf : GoodHecke p (fun n => (qExpansion 1 f).coeff n))
    (hg : GoodHecke p (fun n => (qExpansion 1 g).coeff n))
    (tf : TraceAgreement W f)
    (tg : ∀ q : ℕ, q.Prime → q ≤ (p-5)/6 → (qExpansion 1 g).coeff q = traceAt W q) :
    f = g := by
  apply prime_hecke_test hl f g hf hg
  intro q hq hle
  exact (tf q hq (by omega)).trans (tg q hq hle).symm

/-- An exact-level witness supplies a form with all good traces. -/
theorem exact_prime_form {p : ℕ} (hp : p.Prime) {W : WeierstrassCurve ℤ}
    (level : ∀ {N : ℕ}, Squarefree N →
      (∀ q : ℕ, q.Prime → (q ∣ N ↔ (q : ℤ) ∣ W.Δ)) → N = p)
    (h : ExactLevelData W) :
    ∃ f : CuspForm (gammaLevel p) 2,
      GoodHecke p (fun n => (qExpansion 1 f).coeff n) ∧ TraceAgreement W f := by
  obtain ⟨N, hs, supp, f, ho, hm, hg, _, ht⟩ := h
  have he := level hs supp
  subst N
  have hn (q : ℕ) (hq : q.Prime) (hne : q ≠ p) : ¬ q ∣ p :=
    fun hd => hne ((Nat.prime_dvd_prime_iff_eq hq hp).mp hd)
  refine ⟨f, ⟨ho, hm, fun q hq hlt j => hg q j hq (hn q hq hlt.ne)⟩, ?_⟩
  intro q hq hne
  exact ht q hq (fun hd => hn q hq hne ((supp q hq).mpr hd)) (hn q hq hne)

namespace Curve389A1

/-- The existence assumption is essential. Finite data alone cannot establish modularity. -/
theorem all_good_traces_of_eighteen (h : ExactLevelData (model ℤ))
    (g : CuspForm (gammaLevel 389) 2)
    (hg : GoodHecke 389 (fun n => (qExpansion 1 g).coeff n))
    (check : ∀ q ∈ ({2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61} : Finset ℕ),
      (qExpansion 1 g).coeff q = traceAt (model ℤ) q) :
    TraceAgreement (model ℤ) g := by
  have : Fact (Nat.Prime 389) := ⟨prime389⟩
  obtain ⟨f, hf, tf⟩ := exact_prime_form prime389 exact_level h
  have he : f = g := by
    apply trace_determination (by decide : 6 ≤ 389) hf hg tf
    intro q hq hle
    apply check
    rw [← level389_prime_list, Finset.mem_filter, Finset.mem_range]
    exact ⟨Nat.lt_succ_of_le hle, hq⟩
  exact he ▸ tf

end Curve389A1

#print axioms trace_determination
#print axioms exact_prime_form
#print axioms Curve389A1.all_good_traces_of_eighteen

end BSD
