module

public import BSDOrderFour
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Five equally spaced log-coordinates. Balancing the total weight
does not determine the second moment, even with fixed alternating signs. -/

@[expose] public section
namespace BSD.FiveMasses

open Complex

noncomputable def transform (b : ℂ) (s : ℂ) : ℂ :=
  let x := exp (s - 1)
  (x⁻¹)^2 - b * x⁻¹ + (2*b - 2) - b*x + x^2

theorem symmetry (b s : ℂ) : transform b (2-s) = transform b s ∧ transform b 1 = 0 := by
  constructor
  · simp only [transform, show 2 - s - 1 = -(s - 1) by ring, exp_neg, inv_inv]
    ring
  · simp [transform]
    ring

private noncomputable def step (s : ℂ) := exp (s-1) - 1

private theorem simple : analyticOrderAt step 1 = 1 := by
  have hd : HasDerivAt step 1 1 := by
    have h := (((hasDerivAt_id' (1 : ℂ)).sub_const 1).cexp.sub_const 1)
    simp only [sub_self, exp_zero, mul_one] at h
    exact h
  exact (show AnalyticAt ℂ step 1 by unfold step; fun_prop).analyticOrderAt_eq_one_of_zero_deriv_ne_zero
    (by simp [step]) (by rw [hd.deriv]; exact one_ne_zero)

/-- The transition occurs exactly at b = 4. -/
theorem order (b : ℂ) : analyticOrderAt (transform b) 1 = if b = 4 then 4 else 2 := by
  have ha : AnalyticAt ℂ step 1 := by unfold step; fun_prop
  by_cases h : b = 4
  · subst b
    simp only [↓reduceIte]
    have he : transform 4 = fun s => ((exp (s-1))⁻¹)^2 * (step ^ 4) s := by
      funext s
      simp only [transform, Pi.pow_apply, step]
      field_simp [exp_ne_zero]
      ring
    rw [he, analyticOrderAt_mul_unit (ha.pow 4) (by fun_prop (disch := simp)) (by simp),
      analyticOrderAt_pow ha, simple]
    norm_num [nsmul_eq_mul]
  · simp only [h, ↓reduceIte]
    let u := fun s : ℂ => ((exp (s-1))⁻¹)^2 * (exp (s-1)^2 + (2-b)*exp (s-1) + 1)
    have hu : u 1 ≠ 0 := by
      have he : u 1 = 4-b := by simp [u]; ring
      rw [he]
      exact sub_ne_zero.mpr (Ne.symm h)
    have he : transform b = fun s => u s * (step ^ 2) s := by
      funext s
      simp only [transform, u, Pi.pow_apply, step]
      field_simp [exp_ne_zero]
      ring
    rw [he, analyticOrderAt_mul_unit (ha.pow 2) (by unfold u; fun_prop (disch := simp)) hu,
      analyticOrderAt_pow ha, simple]
    norm_num [nsmul_eq_mul]

theorem same_signs :
    analyticOrderAt (transform 4) 1 = 4 ∧ analyticOrderAt (transform 5) 1 = 2 ∧
    iteratedDeriv 2 (transform 4) 1 = 0 ∧ iteratedDeriv 2 (transform 5) 1 ≠ 0 := by
  have h : analyticOrderAt (transform 4) 1 = ((4 : ℕ) : ℕ∞) := by rw [order]; norm_num
  have g : analyticOrderAt (transform 5) 1 = ((2 : ℕ) : ℕ∞) := by rw [order]; norm_num
  have ha (b : ℂ) : AnalyticAt ℂ (transform b) 1 := by
    unfold transform
    fun_prop (disch := simp)
  exact ⟨by simpa using h, by simpa using g,
    (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (ha 4)).mp h.ge 2 (by decide),
    ((analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero (ha 5)).mp g).2⟩

#print axioms symmetry
#print axioms order
#print axioms same_signs

end BSD.FiveMasses
