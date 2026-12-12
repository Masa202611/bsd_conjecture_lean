module

public import BSDSplitContinuation
public import BSDAwayCoefficients
public import Curve389A1BadEuler
public import Curve389A1ActualEuler
public import BSDThreeReduction

/-! Conditional central vanishing for the actual L-series of 389a1.
No matching eigenvalue at the conductor is required. -/

@[expose] public section
namespace BSD.Curve389A1

open UpperHalfPlane

noncomputable def curveCoeff (n : ℕ) : ℂ := ((model ℚ).LFunction n : ℂ)

theorem curveCoeff_two : curveCoeff 2 = -2 := by
  have hm := (model ℚ).LFunction_isMultiplicative
  have ht := two_hecke_recurrence_of_multiplicative hm actualLFunction_apply_two_pow 1
  norm_num [hm.map_one] at ht
  simp [curveCoeff, ht]

theorem curveCoeff_mul_conductor (n : ℕ) (hn : n ≠ 0) :
    curveCoeff (389*n) = curveCoeff n := by
  have hm := (model ℚ).LFunction_isMultiplicative
  have hc : ∀ u v : ℕ, u.Coprime v → curveCoeff (u*v) = curveCoeff u * curveCoeff v := by
    intro u v huv
    simp [curveCoeff, hm.map_mul_of_coprime huv]
  have hpow (j : ℕ) : curveCoeff (389^(j+1)) = (1 : ℂ) * curveCoeff (389^j) := by
    simp [curveCoeff, actualLFunction_apply_conductor_pow]
  simpa only [one_mul] using mul_prime_of_powers prime389 hc hpow n hn

/-- An analytic continuation on the right half-plane, including the center. -/
def CentralContinuation : Prop :=
  ∃ A : ℂ → ℂ, (∀ s : ℂ, 0 < s.re → DifferentiableAt ℂ A s) ∧
    (∀ s : ℂ, 2 < s.re → LSeriesHasSum curveCoeff s (A s)) ∧ A 1 = 0

theorem split_form_of_exact_level (h : ExactLevelData (model ℤ)) :
    ∃ (f : CuspForm level389Group 2) (c : ℂ),
      (qExpansion 1 f).coeff 1 = 1 ∧
      (∀ n : ℕ, n ≠ 0 → (qExpansion 1 f).coeff (389*n) = c * (qExpansion 1 f).coeff n) ∧
      ModularForm.L (by decide : (0 : ℤ) < 2) f 1 = 0 ∧
      ∀ s : ℂ, 2 < s.re → LSeriesHasSum curveCoeff s
        (splitContinuation 389 c (ModularForm.L (by decide : (0 : ℤ) < 2) f) s) := by
  obtain ⟨N, hs, supp, f, ho, hm, hg, bad, away⟩ :=
    coefficients_away_of_exact_level _ h
  have he := exact_level hs supp
  subst N
  rw [map_model] at away
  let a := fun n => (qExpansion 1 f).coeff n
  have ha : GoodHecke 389 a := by
    refine ⟨ho, hm, fun p hp hl j => hg p j hp ?_⟩
    exact fun hd => hl.ne ((Nat.prime_dvd_prime_iff_eq hp prime389).mp hd)
  have heq (n : ℕ) (hn : ¬ 389 ∣ n) : a n = curveCoeff n :=
    away n (fun h0 => hn (by rw [h0]; exact dvd_zero _))
      (prime389.coprime_iff_not_dvd.mpr hn).symm
  have ht2 : a 2 = -2 := (heq 2 (by decide)).trans curveCoeff_two
  have hpow (j : ℕ) : a (389^(j+1)) = a 389 * a (389^j) := by
    cases j with
    | zero => rw [pow_zero, pow_one, ha.1, mul_one]
    | succ j => exact bad 389 j prime389 dvd_rfl
  have hmul := mul_prime_of_powers prime389 ha.2.1 hpow
  have hk : (0 : ℤ) < 2 := by decide
  let F := ModularForm.L hk f
  have hzero : F 1 = 0 := central_of_two f ha ht2
  refine ⟨f, a 389, ho, hmul, hzero, ?_⟩
  intro s hs
  apply splitContinuation_series prime389 (by linarith : 0 < s.re)
    hmul curveCoeff_mul_conductor heq
  have hsum := CuspForm.hasSum_L hk f (show (2 : ℝ) / 2 + 1 < s.re by norm_num; exact hs)
  rw [CongruenceSubgroup.strictWidthInfty_Gamma0 389] at hsum
  simpa only [Complex.ofReal_one, Complex.one_cpow, one_mul] using! hsum

theorem central_continuation_of_exact_level (h : ExactLevelData (model ℤ)) :
    CentralContinuation := by
  obtain ⟨f, c, _, _, hzero, hsum⟩ := split_form_of_exact_level h
  have hk : (0 : ℤ) < 2 := by decide
  refine ⟨splitContinuation 389 c (ModularForm.L hk f),
    splitContinuation_regular prime389 _ (CuspForm.differentiable_L hk f), hsum, ?_⟩
  rw [splitContinuation, hzero, mul_zero, zero_div]

theorem curve_central_of_three (lift : ThreeLift) :
    ∃ A : ℂ → ℂ, (∀ s : ℂ, 0 < s.re → DifferentiableAt ℂ A s) ∧
      (∀ s : ℂ, 2 < s.re → A s = (model ℚ).LSeries s) ∧ A 1 = 0 := by
  obtain ⟨A, hA, hS, h0⟩ := central_continuation_of_exact_level (both_exact_of_three lift).2
  exact ⟨A, hA, fun s hs => (hS s hs).LSeries_eq.symm, h0⟩

#print axioms curveCoeff_two
#print axioms curveCoeff_mul_conductor
#print axioms split_form_of_exact_level
#print axioms central_continuation_of_exact_level
#print axioms curve_central_of_three

end BSD.Curve389A1
