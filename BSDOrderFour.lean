module

public import BSDAnalyticNormalization
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-! Exact tests for the gap between analytic orders two and four. -/

@[expose] public section
namespace BSD

open Filter
open scoped Topology

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CharZero 𝕜] [CompleteSpace 𝕜]
  {H : 𝕜 → 𝕜}

/-- A certified nonzero fourth derivative is an alternative to a sign bound. -/
theorem order_le_four_of_fourth (ha : AnalyticAt 𝕜 H 1)
    (hn : iteratedDeriv 4 H 1 ≠ 0) : analyticOrderAt H 1 ≤ 4 := by
  by_contra! h
  have h5 : ((5 : ℕ) : ℕ∞) ≤ analyticOrderAt H 1 := by
    rw [show ((5 : ℕ) : ℕ∞) = 4+1 by norm_num, ENat.add_one_le_iff (by simp)]
    exact h
  exact hn ((natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero ha).mp h5 4 (by decide))

omit [CompleteSpace 𝕜] in
/-- Odd jets vanish locally, without any global continuation hypothesis. -/
theorem odd_jet_of_reflection
    (he : (fun s => H (2-s)) =ᶠ[𝓝 1] H) (n : ℕ) (hn : Odd n) :
    iteratedDeriv n H 1 = 0 := by
  have h := he.iteratedDeriv_eq n
  rw [iteratedDeriv_comp_const_sub] at h
  simp only [show (2 : 𝕜)-1 = 1 by norm_num, hn.neg_one_pow, smul_eq_mul, neg_one_mul] at h
  exact neg_eq_self.mp h

/-- The lower bound is exactly the missing second-order identity. -/
theorem four_le_order_iff_second (ha : AnalyticAt 𝕜 H 1)
    (he : (fun s => H (2-s)) =ᶠ[𝓝 1] H) (hz : H 1 = 0) :
    4 ≤ analyticOrderAt H 1 ↔ iteratedDeriv 2 H 1 = 0 := by
  rw [show (4 : ℕ∞) = ((4 : ℕ) : ℕ∞) by norm_num,
    natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero ha]
  constructor
  · exact fun h => h 2 (by decide)
  · intro h i hi
    interval_cases i
    · simpa using hz
    · exact odd_jet_of_reflection he 1 (by decide)
    · exact h
    · exact odd_jet_of_reflection he 3 (by decide)

theorem order_two_or_four (ha : AnalyticAt 𝕜 H 1)
    (he : (fun s => H (2-s)) =ᶠ[𝓝 1] H) (hz : H 1 = 0)
    (hu : analyticOrderAt H 1 ≤ 4) :
    (analyticOrderAt H 1 = 4 ∧ iteratedDeriv 2 H 1 = 0) ∨
    (analyticOrderAt H 1 = 2 ∧ iteratedDeriv 2 H 1 ≠ 0) := by
  by_cases h : iteratedDeriv 2 H 1 = 0
  · exact Or.inl ⟨le_antisymm hu ((four_le_order_iff_second ha he hz).mpr h), h⟩
  · refine Or.inr ⟨?_, h⟩
    rw [show (2 : ℕ∞) = ((2 : ℕ) : ℕ∞) by norm_num,
      analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero ha]
    refine ⟨?_, h⟩
    intro i hi
    interval_cases i
    · simpa using hz
    · exact odd_jet_of_reflection he 1 (by decide)

#print axioms order_le_four_of_fourth
#print axioms odd_jet_of_reflection
#print axioms four_le_order_iff_second
#print axioms order_two_or_four

end BSD
