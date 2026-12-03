module

public import ElevenA1NormCover
public import ElevenA1OrderNorm
import Mathlib.Algebra.Order.Ring.Basic
import Mathlib.Tactic.NormNum

/-!
# Soundness of the finite norm bounds

The integer endpoint operations enclose rational addition, scaling,
multiplication, squares, and cubes. Composing them bounds the norm form.
-/

@[expose] public section

namespace BSD.ElevenA1.NormCover

def Bounds.Contains (a : Bounds) (x : ℚ) : Prop := (a.lo : ℚ) ≤ x ∧ x ≤ (a.hi : ℚ)

variable {a b c : Bounds} {x y z : ℚ}

namespace Bounds

theorem add_contains (hx : a.Contains x) (hy : b.Contains y) : (a.add b).Contains (x + y) := by
  simpa only [Contains, add, Int.cast_add] using
    And.intro (add_le_add hx.1 hy.1) (add_le_add hx.2 hy.2)

private theorem product_between (hx : a.Contains x) (k : ℚ) :
    min (k * (a.lo : ℚ)) (k * (a.hi : ℚ)) ≤ k * x ∧
      k * x ≤ max (k * (a.lo : ℚ)) (k * (a.hi : ℚ)) := by
  rcases le_total 0 k with hk | hk
  · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_left hx.1 hk),
      (mul_le_mul_of_nonneg_left hx.2 hk).trans (le_max_right _ _)⟩
  · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_left hx.2 hk),
      (mul_le_mul_of_nonpos_left hx.1 hk).trans (le_max_left _ _)⟩

theorem scale_contains (hx : a.Contains x) (k : ℤ) : (a.scale k).Contains ((k : ℚ) * x) := by
  simpa only [Contains, scale, Int.cast_min, Int.cast_max, Int.cast_mul] using
    product_between hx (k : ℚ)

theorem mul_contains (hx : a.Contains x) (hy : b.Contains y) : (a.mul b).Contains (x * y) := by
  have h := product_between hx y
  have hlo := product_between hy (a.lo : ℚ)
  have hhi := product_between hy (a.hi : ℚ)
  simp only [mul_comm y] at h
  simp only [Contains, mul, Int.cast_min, Int.cast_max, Int.cast_mul]
  exact ⟨(le_min ((min_le_left _ _).trans hlo.1) ((min_le_right _ _).trans hhi.1)).trans h.1,
    h.2.trans (max_le (hlo.2.trans (le_max_left _ _)) (hhi.2.trans (le_max_right _ _)))⟩

private theorem sq_le_sq_of_nonpos {x y : ℚ} (hxy : x ≤ y) (hy : y ≤ 0) : y ^ 2 ≤ x ^ 2 := by
  have h := pow_le_pow_left₀ (a := -y) (b := -x) (neg_nonneg.mpr hy) (neg_le_neg hxy) 2
  simpa only [neg_sq] using h

theorem sq_contains (hx : a.Contains x) : a.sq.Contains (x ^ 2) := by
  change ((if a.lo ≤ 0 ∧ 0 ≤ a.hi then 0 else min (a.lo ^ 2) (a.hi ^ 2) : ℤ) : ℚ) ≤ x ^ 2 ∧
    x ^ 2 ≤ (max (a.lo ^ 2) (a.hi ^ 2) : ℤ)
  have hupper : x ^ 2 ≤ max ((a.lo : ℚ) ^ 2) ((a.hi : ℚ) ^ 2) := by
    rcases le_total 0 x with h | h
    · exact (pow_le_pow_left₀ h hx.2 2).trans (le_max_right _ _)
    · exact (sq_le_sq_of_nonpos hx.1 h).trans (le_max_left _ _)
  refine ⟨?_, by simpa only [Int.cast_max, Int.cast_pow] using hupper⟩
  by_cases h : a.lo ≤ 0 ∧ 0 ≤ a.hi
  · simpa only [ite_eq_left h, Int.cast_zero] using sq_nonneg x
  · simp only [ite_eq_right h, Int.cast_min, Int.cast_pow]
    rcases le_total 0 a.lo with hl | hl
    · exact (min_le_left _ _).trans (pow_le_pow_left₀ (by exact_mod_cast hl) hx.1 2)
    · have hh : a.hi ≤ 0 := le_of_not_ge (fun hhi => h ⟨hl, hhi⟩)
      exact (min_le_right _ _).trans (sq_le_sq_of_nonpos hx.2 (by exact_mod_cast hh))

theorem cube_contains (hx : a.Contains x) : a.cube.Contains (x ^ 3) := by
  have ho : Odd (3 : ℕ) := ⟨1, by decide⟩
  simpa only [Contains, cube, Int.cast_pow] using
    And.intro (ho.pow_le_pow.mpr hx.1) (ho.pow_le_pow.mpr hx.2)

end Bounds

theorem normBounds_contains (hx : a.Contains x) (hy : b.Contains y) (hz : c.Contains z) :
    (normBounds a b c).Contains (orderNormForm x y z) := by
  have h₁ := Bounds.add_contains (Bounds.cube_contains hx)
    (Bounds.scale_contains (Bounds.mul_contains (Bounds.sq_contains hx) hy) 2)
  have h₂ := Bounds.add_contains h₁
    (Bounds.scale_contains (Bounds.mul_contains (Bounds.sq_contains hx) hz) 4)
  have h₃ := Bounds.add_contains h₂
    (Bounds.scale_contains (Bounds.mul_contains (Bounds.mul_contains hx hy) hz) 6)
  have h₄ := Bounds.add_contains h₃
    (Bounds.scale_contains (Bounds.mul_contains hx (Bounds.sq_contains hz)) 8)
  have h₅ := Bounds.add_contains h₄ (Bounds.scale_contains (Bounds.cube_contains hy) (-2))
  have h₆ := Bounds.add_contains h₅
    (Bounds.scale_contains (Bounds.mul_contains (Bounds.sq_contains hy) hz) (-4))
  simpa only [normBounds, orderNormForm, Int.cast_ofNat, Int.cast_neg, sub_eq_add_neg, neg_mul,
    mul_assoc] using Bounds.add_contains h₆ (Bounds.scale_contains (Bounds.cube_contains hz) 4)

#print axioms normBounds_contains

end BSD.ElevenA1.NormCover
