module

public import ElevenA1ThreeDivision
public import Curve389A1ExactCentral
import Mathlib.Tactic.FieldSimp

/-! A projective test for rational roots of the three-division polynomial.
The same finite obstruction at two applies to 11a1 and 389a1. -/

@[expose] public section

namespace BSD

open WeierstrassCurve Polynomial

def NoThreeRootMod (W : WeierstrassCurve ℤ) (p : ℕ) : Prop :=
  ∀ a b : ZMod p, 3*a^4 + (W.b₂ : ZMod p)*a^3*b + 3*W.b₄*a^2*b^2 +
    3*W.b₆*a*b^3 + W.b₈*b^4 = 0 → a = 0 ∧ b = 0

theorem no_three_root {W : WeierstrassCurve ℤ} {p : ℕ} [Fact p.Prime]
    (test : NoThreeRootMod W p) (x : ℚ) :
    (W.map (Int.castRingHom ℚ)).Ψ₃.eval x ≠ 0 := by
  intro h
  let a : ℤ := x.num
  let b : ℤ := x.den
  have hb : (b : ℚ) ≠ 0 := by
    dsimp [b]
    exact_mod_cast x.den_ne_zero
  have hx : (a : ℚ) / (b : ℚ) = x := by simpa [a,b] using x.num_div_den
  have he : 3*a^4 + W.b₂*a^3*b + 3*W.b₄*a^2*b^2 + 3*W.b₆*a*b^3 + W.b₈*b^4 = 0 := by
    have hq : 3*(a : ℚ)^4 + (W.b₂ : ℚ)*a^3*b + 3*W.b₄*a^2*b^2 +
        3*W.b₆*a*b^3 + W.b₈*b^4 = 0 := by
      simp [Ψ₃, map_b₂, map_b₄, map_b₆, map_b₈] at h
      rw [← hx] at h
      field_simp at h
      ring_nf at h ⊢
      exact h
    exact_mod_cast hq
  have hm := congrArg (Int.castRingHom (ZMod p)) he
  simp only [map_add, map_mul, map_pow, map_ofNat, map_zero, Int.coe_castRingHom] at hm
  obtain ⟨ha,hb'⟩ := test _ _ hm
  have hg : Int.gcd a b = 1 := by
    rw [Int.gcd_def]
    simpa only [a,b,Int.natAbs_natCast] using x.reduced
  have hz := Int.gcd_eq_gcd_ab a b
  rw [hg, Nat.cast_one] at hz
  have hh := congrArg (Int.castRingHom (ZMod p)) hz
  simp [ha,hb'] at hh

theorem common_obstruction :
    NoThreeRootMod (ElevenA1.model ℤ) 2 ∧ NoThreeRootMod (Curve389A1.model ℤ) 2 := by
  unfold NoThreeRootMod
  decide +kernel

/-- The external theorem still to be verified in a compatible environment. -/
def ThreeLift : Prop :=
  ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 →
    (∀ p : ℕ, p.Prime → (p : ℤ) ∣ W.Δ → ¬ (p : ℤ) ∣ W.c₄) →
    (W.map (Int.castRingHom ℚ)).Δ ≠ 0 →
    (∀ x : ℚ, (W.map (Int.castRingHom ℚ)).Ψ₃.eval x ≠ 0) → ExactLevelData W

theorem exact_of_obstruction (lift : ThreeLift) {W : WeierstrassCurve ℤ}
    (hs : W.Δ ≠ 0 ∧ (∀ p : ℕ, p.Prime → (p : ℤ) ∣ W.Δ → ¬ (p : ℤ) ∣ W.c₄))
    {p : ℕ} [Fact p.Prime] (test : NoThreeRootMod W p) : ExactLevelData W := by
  apply lift W hs.1 hs.2 _ (no_three_root test)
  rw [map_Δ, Int.coe_castRingHom]
  change (W.Δ : ℚ) ≠ 0
  exact_mod_cast hs.1

theorem both_exact_of_three (lift : ThreeLift) :
    ExactLevelData (ElevenA1.model ℤ) ∧ ExactLevelData (Curve389A1.model ℤ) := by
  refine ⟨exact_of_obstruction lift ElevenA1.semistable_input common_obstruction.1,
    exact_of_obstruction lift ?_ common_obstruction.2⟩
  rw [Curve389A1.discriminant]
  refine ⟨by decide, ?_⟩
  intro p hp hd
  have hn : p ∣ 389 := by exact_mod_cast hd
  have he := (Nat.prime_dvd_prime_iff_eq hp prime389).mp hn
  subst p
  decide +kernel

open UpperHalfPlane

theorem rank_and_central_of_three (lift : ThreeLift) :
    (∃ A : ℂ → ℂ, Differentiable ℂ A ∧
      (∀ s : ℂ, 2 < s.re → A s = (ElevenA1.model ℚ).LSeries s) ∧
      analyticOrderAt A 1 = (Module.finrank ℤ ElevenA1.RationalPoints : ℕ∞)) ∧
    (∃ f : CuspForm (gammaLevel 389) 2,
      GoodHecke 389 (fun n => (qExpansion 1 f).coeff n) ∧
      (qExpansion 1 f).coeff 2 = -2 ∧ ModularForm.L (by decide : (0 : ℤ) < 2) f 1 = 0) := by
  obtain ⟨h11,h389⟩ := both_exact_of_three lift
  exact ⟨ElevenA1.rank_eq_of_exact_level h11,
    Curve389A1.form_central_of_exact_level h389⟩

#print axioms no_three_root
#print axioms common_obstruction
#print axioms exact_of_obstruction
#print axioms both_exact_of_three
#print axioms rank_and_central_of_three

end BSD
