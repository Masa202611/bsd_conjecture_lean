module

public import BSDPrimeParity
public import Curve389A1OrderTransfer
public import Curve389A1MellinBound

/-! A sharp alternative for a positive central order at conductor 389. -/

@[expose] public section
namespace BSD.Curve389A1

open UpperHalfPlane

def CurveContinuation (A : ℂ → ℂ) : Prop :=
  (∀ s : ℂ, 0 < s.re → DifferentiableAt ℂ A s) ∧
  (∀ s : ℂ, 2 < s.re → A s = (model ℚ).LSeries s)

def LinkedForm (f : CuspForm level389Group 2) : Prop :=
  (qExpansion 1 f).coeff 1 = 1 ∧
  (∀ n : ℕ, n ≠ 0 → (qExpansion 1 f).coeff (389*n) =
    (qExpansion 1 f).coeff 389 * (qExpansion 1 f).coeff n) ∧
  ∀ A, CurveContinuation A → ∀ s : ℂ, 0 < s.re → analyticOrderAt A s =
    analyticOrderAt (ModularForm.L (by decide : (0 : ℤ) < 2) f) s

theorem linked_form_of_exact_level (h : ExactLevelData (model ℤ)) :
    ∃ (f : CuspForm level389Group 2) (A : ℂ → ℂ), LinkedForm f ∧
      CurveContinuation A ∧ 0 < analyticOrderAt A 1 ∧ analyticOrderAt A 1 < ⊤ := by
  obtain ⟨f, A, ho, he, hA, hS, ha, ht⟩ := order_transfer_of_exact_level h
  exact ⟨f, A, ⟨ho, he, fun B hb => ht B hb.1 hb.2⟩, ⟨hA, hS⟩, ha⟩

theorem curve_order_sign {f : CuspForm level389Group 2} (hf : LinkedForm f)
    {A : ℂ → ℂ} (hA : CurveContinuation A) {r : ℕ} (hr : analyticOrderAt A 1 = r) :
    (qExpansion 1 f).coeff 389 = (-1 : ℂ)^r := by
  let _ : Fact (Nat.Prime 389) := ⟨prime389⟩
  rw [hf.2.2 A hA 1 (by simp)] at hr
  exact prime_order_sign (p := 389) f _ hf.2.1 hr

theorem order_two_iff {f : CuspForm level389Group 2} (hf : LinkedForm f)
    {A : ℂ → ℂ} (hA : CurveContinuation A) (hp : 0 < analyticOrderAt A 1) :
    analyticOrderAt A 1 = 2 ↔
      (qExpansion 1 f).coeff 389 = 1 ∧ analyticOrderAt A 1 ≤ 3 := by
  constructor
  · intro h
    have hs := curve_order_sign hf hA (r := 2) (by simpa using h)
    exact ⟨by simpa using hs, by rw [h]; norm_num⟩
  · rintro ⟨hs, hu⟩
    let n := (analyticOrderAt A 1).toNat
    have hn : analyticOrderAt A 1 = (n : ℕ∞) :=
      (ENat.natCast_toNat (ne_top_of_le_ne_top (by simp) hu)).symm
    have hsign := curve_order_sign hf hA hn
    rw [hn] at hu hp ⊢
    have hl : 0 < n := by exact_mod_cast hp
    have hh : n ≤ 3 := by exact_mod_cast hu
    rcases (show n = 1 ∨ n = 2 ∨ n = 3 by omega) with h | h | h
    · norm_num [h, hs] at hsign
    · norm_num [h]
    · norm_num [h, hs] at hsign

#print axioms linked_form_of_exact_level
#print axioms curve_order_sign
#print axioms order_two_iff

end BSD.Curve389A1
