module

public import Curve389A1CentralMellin
public import Curve389A1HeckeExpansion
public import Curve389A1Local
public import Curve389A1TwoEuler
public import ElevenA1CuspL

/-! Connect the arithmetic recurrence and the winding certificate. -/

@[expose] public section

namespace BSD.Curve389A1

open UpperHalfPlane

/-- The reduction point count fixes the inverse good-prime polynomial at 2. -/
theorem twoEulerSeries_eq_of_point_count :
    twoEulerSeries = PowerSeries.invOfUnit
      (1 - PowerSeries.C ((2 : ℤ) + 1 - (Nat.card (model (ZMod 2)).toAffine.Point : ℤ)) *
        PowerSeries.X + PowerSeries.C 2 * PowerSeries.X ^ 2) 1 := by
  unfold twoEulerSeries
  rw [pointTrace_two, map_neg, neg_mul, sub_neg_eq_add]

/-- Coefficient agreement with a multiplicative series with the required
Euler factor at 2 supplies the central vanishing of the cusp form. -/
theorem cuspL_one_eq_zero_of_twoEulerSeries (f : CuspForm level389Group 2)
    {a : ArithmeticFunction ℤ} (ha : a.IsMultiplicative)
    (hTwo : ∀ j : ℕ, a (2 ^ j) = PowerSeries.coeff j twoEulerSeries)
    (hCoeff : ∀ n : ℕ, n ≠ 0 → (qExpansion 1 f).coeff n = (a n : ℂ)) :
    ModularForm.L (by decide : (0 : ℤ) < 2) f 1 = 0 := by
  have hWidth := CongruenceSubgroup.strictWidthInfty_Gamma0 389
  have hOne : (1 : ℝ) ∈ level389Group.strictPeriods := by
    rw [← hWidth]
    exact level389Group.strictWidthInfty_mem_strictPeriods
  have hCoeffAll (n : ℕ) : (qExpansion 1 f).coeff n = (a n : ℂ) := by
    by_cases hn : n = 0
    · subst n
      rw [CuspFormClass.qExpansion_coeff_zero f zero_lt_one hOne]
      simp
    · exact hCoeff n hn
  apply cuspL_one_eq_zero_of_hecke_equation f
  apply hecke_equation_of_qExpansion_recurrence f hWidth
  intro n
  simp only [hCoeffAll]
  have h := two_hecke_recurrence_of_multiplicative ha hTwo n
  by_cases hn : n % 2 = 0
  · simp only [ite_eq_left hn] at h ⊢
    exact_mod_cast h
  · simp only [ite_eq_right hn] at h ⊢
    exact_mod_cast h

/-- An entire continuation of the same Dirichlet series has the same central
vanishing. The agreement of all positive coefficients is the modularity input. -/
theorem dirichletContinuation_one_eq_zero_of_twoEulerSeries (f : CuspForm level389Group 2)
    {a : ArithmeticFunction ℤ} (ha : a.IsMultiplicative)
    (hTwo : ∀ j : ℕ, a (2 ^ j) = PowerSeries.coeff j twoEulerSeries)
    (hCoeff : ∀ n : ℕ, n ≠ 0 → (qExpansion 1 f).coeff n = (a n : ℂ))
    {A : ℂ → ℂ} (hA : Differentiable ℂ A)
    (hSeries : ∀ s : ℂ, 2 < s.re → A s = LSeries (fun n => (a n : ℂ)) s) : A 1 = 0 := by
  have hk : (0 : ℤ) < 2 := by decide
  have hEq := BSD.ElevenA1.cuspL_eq_of_dirichlet_coefficients hk f
    (CongruenceSubgroup.strictWidthInfty_Gamma0 389) hCoeff hA (by
      intro s hs
      apply hSeries s
      norm_num at hs
      exact hs)
  rw [hEq]
  exact cuspL_one_eq_zero_of_twoEulerSeries f ha hTwo hCoeff

#print axioms cuspL_one_eq_zero_of_twoEulerSeries
#print axioms twoEulerSeries_eq_of_point_count
#print axioms dirichletContinuation_one_eq_zero_of_twoEulerSeries

end BSD.Curve389A1
