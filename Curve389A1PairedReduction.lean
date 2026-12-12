module

public import Curve389A1Reduction19
public import BSDLocalDivisibility
import Mathlib.Tactic.Ring

/-! Two independent local tests for the coefficients of the points on 389a1. -/

@[expose] public section

namespace BSD.LocalDivisibility

/-- Two linear tests with coprime determinant detect both coordinates. -/
theorem paired_tests_iff {n a b c d : ℤ} (h : IsCoprime n (a*d - b*c)) (u v : ℤ) :
    (n ∣ a*u + b*v ∧ n ∣ c*u + d*v) ↔ (n ∣ u ∧ n ∣ v) := by
  constructor
  · rintro ⟨hx, hy⟩
    obtain ⟨s, t, hst⟩ := h
    have cancel (x : ℤ) (hx : n ∣ (a*d - b*c)*x) : n ∣ x := by
      calc
        n ∣ s*n*x + t*((a*d - b*c)*x) :=
          dvd_add (dvd_mul_of_dvd_left (dvd_mul_left n s) x) (dvd_mul_of_dvd_right hx t)
        _ = (s*n + t*(a*d - b*c))*x := by ring
        _ = x := by rw [hst, one_mul]
    constructor
    · apply cancel
      rw [show (a*d - b*c)*u = d*(a*u + b*v) - b*(c*u + d*v) by ring]
      exact dvd_sub (dvd_mul_of_dvd_right hx d) (dvd_mul_of_dvd_right hy b)
    · apply cancel
      rw [show (a*d - b*c)*v = a*(c*u + d*v) - c*(a*u + b*v) by ring]
      exact dvd_sub (dvd_mul_of_dvd_right hy a) (dvd_mul_of_dvd_right hx c)
  · rintro ⟨hu, hv⟩
    exact ⟨dvd_add (dvd_mul_of_dvd_right hu a) (dvd_mul_of_dvd_right hv b),
      dvd_add (dvd_mul_of_dvd_right hu c) (dvd_mul_of_dvd_right hv d)⟩

end BSD.LocalDivisibility

namespace BSD.Curve389A1

open WeierstrassCurve.Affine

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
local notation "W₂" => WeierstrassCurve.toAffine (model (ZMod 2))
local notation "W₁₉" => WeierstrassCurve.toAffine (model (ZMod 19))
local instance : Fact (Nat.Prime 19) := ⟨by decide⟩
local instance : (model (ZMod 2)).IsElliptic :=
  (model (ZMod 2)).isElliptic_iff.mpr (by decide)
local instance : (model (ZMod 19)).IsElliptic :=
  (model (ZMod 19)).isElliptic_iff.mpr (by decide)

theorem smooth_two (x : ZMod 2) : (W₂).Nonsingular x 0 := by
  apply ((W₂).equation_iff_nonsingular_of_Δ_ne_zero (by decide)).mp
  apply ((W₂).equation_iff x 0).mpr
  revert x
  decide

def firstAtTwo : (W₂).Point := .some 0 0 (smooth_two 0)
def secondAtTwo : (W₂).Point := .some 1 0 (smooth_two 1)

private theorem double_first : firstAtTwo + firstAtTwo = -secondAtTwo := by
  unfold firstAtTwo secondAtTwo
  rw [Point.neg_some, Point.add_some (by decide), Point.some.injEq]
  decide +kernel

theorem reduction_two_iff (u v : ℤ) :
    (∃ y : (W₂).Point, (5 : ℕ) • y = u • firstAtTwo + v • secondAtTwo) ↔
      (5 : ℤ) ∣ u - 2*v := by
  have kill (x : (W₂).Point) : (5 : ℕ) • x = 0 := by
    simpa only [pointCount_two] using (card_nsmul_eq_zero' (x := x))
  have ord : addOrderOf firstAtTwo = 5 :=
    addOrderOf_eq_prime (kill _) (Point.some_ne_zero _)
  have rel : secondAtTwo = (-2 : ℤ) • firstAtTwo := by
    rw [neg_zsmul, two_zsmul, double_first, neg_neg]
  rw [rel, ← mul_zsmul, ← add_zsmul, show u + v * -2 = u - 2*v by ring]
  simp only [kill, exists_const]
  rw [eq_comm, ← addOrderOf_dvd_iff_zsmul_eq_zero, ord]
  norm_num

/-- Detection on the integer span, with no assumption on the global rank. -/
theorem paired_reduction_iff (u v : ℤ) :
    ((∃ y : (W₁₉).Point, (5 : ℕ) • y = u • reducedP1 + v • reducedP2) ∧
     (∃ y : (W₂).Point, (5 : ℕ) • y = u • firstAtTwo + v • secondAtTwo)) ↔
      (5 : ℤ) ∣ u ∧ (5 : ℤ) ∣ v := by
  rw [reduction_mem_five_multiples_iff, reduction_two_iff]
  simpa only [one_mul, neg_mul, sub_eq_add_neg] using
    LocalDivisibility.paired_tests_iff (n := 5) (a := 1) (b := 1) (c := 1) (d := -2)
      ⟨-1, -2, by decide⟩ u v

#print axioms BSD.LocalDivisibility.paired_tests_iff
#print axioms reduction_two_iff
#print axioms paired_reduction_iff

end BSD.Curve389A1
