module

public import Mathlib.NumberTheory.ModularForms.QExpansion
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! A coefficient recurrence supplies the functional weight-two Hecke equation. -/

@[expose] public section

namespace BSD.Curve389A1

open Complex Function UpperHalfPlane

private theorem hasSum_select_even {g : ℕ → ℂ} {s : ℂ} (hs : HasSum g s)
    (hOdd : ∀ n, g (2 * n + 1) = 0) : HasSum (fun n => g (2 * n)) s := by
  have hEvenSum := hs.summable.comp_injective
    (show Injective (fun n : ℕ => 2 * n) by
      intro m n h
      change 2 * m = 2 * n at h
      omega)
  have hOddSum : HasSum (fun n => g (2 * n + 1)) 0 :=
    hasSum_zero.congr_fun hOdd
  have hAll := HasSum.even_add_odd hEvenSum.hasSum hOddSum
  rw [add_zero] at hAll
  exact (hAll.unique hs) ▸ hEvenSum.hasSum

/-- Averaging a convergent expansion at the two square roots keeps precisely
the even-indexed coefficients, now evaluated at the squared argument. -/
theorem hasSum_even_coefficients {a : ℕ → ℂ} {w f₁ f₂ : ℂ}
    (h₁ : HasSum (fun n => a n * w ^ n) f₁)
    (h₂ : HasSum (fun n => a n * (-w) ^ n) f₂) :
    HasSum (fun n => a (2 * n) * (w ^ 2) ^ n) (f₁ / 2 + f₂ / 2) := by
  refine (hasSum_select_even ((h₁.div_const 2).add (h₂.div_const 2)) ?_).congr_fun ?_
  · intro n
    simp only [pow_succ, pow_mul]
    ring
  · intro n
    rw [pow_mul, pow_mul, neg_sq]
    ring

/-- The expansion of `2 f(2z)` contributes `2 a(n/2)` at an even
index and zero at an odd index. -/
theorem hasSum_double_argument {a : ℕ → ℂ} {q v : ℂ}
    (h : HasSum (fun n => a n * (q ^ 2) ^ n) v) :
    HasSum (fun n => (if n % 2 = 0 then 2 * a (n / 2) else 0) * q ^ n) (2 * v) := by
  let g (n : ℕ) := (if n % 2 = 0 then 2 * a (n / 2) else 0) * q ^ n
  change HasSum g (2 * v)
  have hEven : HasSum (fun n => g (2 * n)) (2 * v) := by
    refine (h.mul_left 2).congr_fun fun n => ?_
    have hmod : (2 * n) % 2 = 0 := by omega
    have hdiv : (2 * n) / 2 = n := by omega
    simp only [g, hmod, ite_true, hdiv, pow_mul, mul_assoc]
  have hOdd : HasSum (fun n => g (2 * n + 1)) 0 := by
    refine hasSum_zero.congr_fun fun n => ?_
    have hmod : (2 * n + 1) % 2 ≠ 0 := by omega
    simp only [g, ite_eq_right hmod, zero_mul]
  have hAll : HasSum g (2 * v + 0) := HasSum.even_add_odd hEven hOdd
  rwa [add_zero] at hAll

local notation "πC" => (Real.pi : ℂ)

private theorem qParam_one (z : ℂ) : Periodic.qParam 1 z = exp (2 * πC * I * z) := by
  simp [Periodic.qParam]

set_option maxHeartbeats 400000 in
/-- For a cusp of width one, the coefficient recurrence yields the
functional Hecke equation used by the winding certificate. -/
theorem hecke_equation_of_qExpansion_recurrence {Γ : Subgroup (GL (Fin 2) ℝ)}
    [Γ.IsArithmetic] (f : CuspForm Γ 2) (hWidth : Γ.strictWidthInfty = 1)
    (hRec : ∀ n : ℕ, (qExpansion 1 f).coeff (2 * n) +
      (if n % 2 = 0 then 2 * (qExpansion 1 f).coeff (n / 2) else 0) =
        -2 * (qExpansion 1 f).coeff n) :
    ∀ z ∈ upperHalfPlaneSet, let F := fun w : ℂ => f (ofComplex w)
      2 * F z + (2 * F (2 * z) + (F (z / 2) / 2 + F ((z + 1) / 2) / 2)) = 0 := by
  intro z hz
  let a (n : ℕ) := (qExpansion 1 f).coeff n
  let q := Periodic.qParam 1 z
  let w := Periodic.qParam 1 (z / 2)
  let F (u : ℂ) := f (ofComplex u)
  change 2 * F z + (2 * F (2 * z) + (F (z / 2) / 2 + F ((z + 1) / 2) / 2)) = 0
  have hSeries {u : ℂ} (hu : u ∈ upperHalfPlaneSet) :
      HasSum (fun n => a n * Periodic.qParam 1 u ^ n) (F u) := by
    have hOne : (1 : ℝ) ∈ Γ.strictPeriods := by
      rw [← hWidth]
      exact Γ.strictWidthInfty_mem_strictPeriods
    have hU : ((ofComplex u : ℍ) : ℂ) = u := by rw [ofComplex_apply_of_im_pos hu]
    have hSum : HasSum (fun n => a n * Periodic.qParam 1 ((ofComplex u : ℍ) : ℂ) ^ n) (F u) :=
      ModularForm.hasSum_qExpansion (Γ := Γ) f zero_lt_one hOne (ofComplex u)
    rwa [hU] at hSum
  have hz2 : 2 * z ∈ upperHalfPlaneSet := by
    change 0 < (2 * z).im
    simpa [mul_im] using mul_pos (show (0 : ℝ) < 2 by norm_num) (show 0 < z.im from hz)
  have hhalf : z / 2 ∈ upperHalfPlaneSet := by
    change 0 < (z / 2).im
    simpa only [div_ofNat_im, Nat.cast_ofNat] using
      div_pos (show 0 < z.im from hz) (show (0 : ℝ) < 2 by norm_num)
  have hshift : (z + 1) / 2 ∈ upperHalfPlaneSet := by
    change 0 < ((z + 1) / 2).im
    simpa only [div_ofNat_im, Nat.cast_ofNat, add_im, one_im, add_zero] using
      div_pos (show 0 < z.im from hz) (show (0 : ℝ) < 2 by norm_num)
  have hSq : w ^ 2 = q := by
    dsimp [w, q]
    rw [qParam_one, qParam_one, ← exp_natCast_mul]
    congr 1
    norm_num only [Nat.cast_ofNat]
    ring
  have hDbl : Periodic.qParam 1 (2 * z) = q ^ 2 := by
    dsimp [q]
    rw [qParam_one, qParam_one, ← exp_natCast_mul]
    congr 1
    norm_num only [Nat.cast_ofNat]
    ring
  have hShift : Periodic.qParam 1 ((z + 1) / 2) = -w := by
    dsimp [w]
    rw [qParam_one, qParam_one, show 2 * πC * I * ((z + 1) / 2) =
      2 * πC * I * (z / 2) + πC * I by ring, exp_add, exp_pi_mul_I, mul_neg_one]
  have hShiftSeries := hSeries hshift
  rw [hShift] at hShiftSeries
  have hDblSeries := hSeries hz2
  rw [hDbl] at hDblSeries
  have hEven := hasSum_even_coefficients (hSeries hhalf) hShiftSeries
  change HasSum (fun n => a (2 * n) * (w ^ 2) ^ n) _ at hEven
  rw [hSq] at hEven
  have hCombined := (hasSum_double_argument hDblSeries).add hEven
  have hEigen := (hSeries hz).mul_left (-2)
  have hTerms : HasSum (fun n => -2 * (a n * q ^ n))
      (2 * F (2 * z) + (F (z / 2) / 2 + F ((z + 1) / 2) / 2)) := by
    refine hCombined.congr_fun fun n => ?_
    have hRec' : a (2 * n) + (if n % 2 = 0 then 2 * a (n / 2) else 0) = -2 * a n := hRec n
    change -2 * (a n * q ^ n) =
      (if n % 2 = 0 then 2 * a (n / 2) else 0) * q ^ n + a (2 * n) * q ^ n
    rw [← add_mul, add_comm _ (a (2 * n)), hRec', mul_assoc]
  linear_combination hTerms.unique hEigen

#print axioms hasSum_even_coefficients
#print axioms hasSum_double_argument
#print axioms hecke_equation_of_qExpansion_recurrence

end BSD.Curve389A1
