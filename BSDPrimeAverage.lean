module

public import BSDCuspCharts
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.FieldSimp

/-! Extraction of the multiples of a prime by averaging the translated q-series. -/

@[expose] public section
namespace BSD

open UpperHalfPlane Complex Finset
local notation "Q" => Function.Periodic.qParam

variable (p : ℕ) [NeZero p]

noncomputable def branch (j : ℕ) (z : ℍ) : ℍ :=
  ⟨((z : ℂ) + j) / p, by
    simpa using div_pos z.im_pos (Nat.cast_pos.mpr (NeZero.pos p) : (0 : ℝ) < p)⟩

theorem branch_q (j : ℕ) (z : ℍ) :
    Q 1 (branch p j z) = Q 1 (branch p 0 z) * exp (2 * Real.pi * I / p) ^ j := by
  simp only [branch, Function.Periodic.qParam, ← exp_natCast_mul, ← exp_add,
    ofReal_one, Nat.cast_zero]
  congr 1
  ring

theorem branch_sum (n : ℕ) (z : ℍ) :
    ∑ j ∈ range p, Q 1 (branch p j z) ^ n =
      if p ∣ n then (p : ℂ) * Q 1 (branch p 0 z) ^ n else 0 := by
  let w := exp (2 * Real.pi * I / p)
  have hw : IsPrimitiveRoot w p := Complex.isPrimitiveRoot_exp p (NeZero.ne p)
  have h (j : ℕ) : Q 1 (branch p j z) ^ n = Q 1 (branch p 0 z) ^ n * (w^n)^j := by
    rw [branch_q, mul_pow, ← pow_mul, Nat.mul_comm j, pow_mul]
  rw [sum_congr rfl (fun j _ => h j), ← mul_sum]
  split
  next hd => simp [(hw.pow_eq_one_iff_dvd n).mpr hd, mul_comm]
  next hd =>
    have hne := (hw.pow_eq_one_iff_dvd n).not.mpr hd
    rw [geom_sum_eq hne, ← pow_mul, Nat.mul_comm n, pow_mul, hw.pow_eq_one]
    simp

theorem cusp_average (f : CuspForm (gammaLevel p) 2) (c : ℂ)
    (he : ∀ n : ℕ, (qExpansion 1 f).coeff (p*n) = c * (qExpansion 1 f).coeff n)
    (z : ℍ) : ∑ j ∈ range p, f (branch p j z) = p * (c * f z) := by
  have hw : (1 : ℝ) ∈ (gammaLevel p).strictPeriods := by
    rw [← CongruenceSubgroup.strictWidthInfty_Gamma0 p]
    exact (gammaLevel p).strictWidthInfty_mem_strictPeriods
  let a := fun n => (qExpansion 1 f).coeff n
  have h (u : ℍ) : HasSum (fun n => a n * Q 1 u ^ n) (f u) :=
    ModularForm.hasSum_qExpansion (Γ := gammaLevel p) f one_pos hw u
  have H := hasSum_sum (s := range p)
    (f := fun j n => a n * Q 1 (branch p j z) ^ n) (a := fun j => f (branch p j z))
    (fun j _ => h _)
  let g := fun n => ∑ j ∈ range p, a n * Q 1 (branch p j z) ^ n
  have hi : Function.Injective (fun n : ℕ => p*n) :=
    fun _ _ eq => Nat.eq_of_mul_eq_mul_left (NeZero.pos p) eq
  have hm : ∀ n, n ∉ Set.range (fun k : ℕ => p*k) → g n = 0 := by
    intro n hn
    have hnd : ¬ p ∣ n := fun ⟨k,hk⟩ => hn ⟨k,hk.symm⟩
    simp only [g, ← mul_sum, branch_sum, ite_eq_right hnd, mul_zero]
  have hq : Q 1 (branch p 0 z) ^ p = Q 1 z := by
    have hp : (p : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne p
    simp only [branch, Function.Periodic.qParam, ← exp_natCast_mul, ofReal_one, Nat.cast_zero]
    congr 1
    field_simp
    ring
  refine H.unique ((hi.hasSum_iff hm).mp ?_)
  refine (((h z).mul_left c).mul_left (p : ℂ)).congr_fun fun n => ?_
  simp only [Function.comp_apply, g, ← mul_sum, branch_sum, dvd_mul_right, ite_true,
    pow_mul, hq, a, he]
  ring

#print axioms branch_q
#print axioms branch_sum
#print axioms cusp_average

end BSD
