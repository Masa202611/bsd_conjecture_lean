module

public import BSDHornerBound
import Mathlib.Tactic.Linarith

/-! A one-sided integer Horner certificate on a closed real interval.
The seed bounds the unprocessed suffix before multiplication by x. -/

@[expose] public section
namespace BSD.Horner

def fused (L R D S seed : ℤ) : List ℤ → ℤ
  | [] => seed
  | a :: l =>
    let z := fused L R D S seed l
    S*a + min (L*z) (R*z) / D

theorem floor_step {L R D : ℤ} {x : ℝ} (hd : 0 < D)
    (hl : L ≤ x * D) (hr : x * D ≤ R) (z : ℤ) :
    ((min (L*z) (R*z) / D : ℤ) : ℝ) ≤ x * z := by
  have hd' : (0 : ℝ) < D := by exact_mod_cast hd
  apply le_of_mul_le_mul_right _ hd'
  have h : ((min (L*z) (R*z) / D : ℤ) : ℝ) * D ≤
      ((min (L*z) (R*z) : ℤ) : ℝ) := by
    exact_mod_cast Int.ediv_mul_le (min (L*z) (R*z)) hd.ne'
  refine h.trans ?_
  rw [mul_right_comm x]
  rcases le_total 0 (z : ℝ) with hp | hn
  · exact (Int.cast_le.mpr (min_le_left _ _)).trans (by
      rw [Int.cast_mul]
      exact mul_le_mul_of_nonneg_right hl hp)
  · exact (Int.cast_le.mpr (min_le_right _ _)).trans (by
      rw [Int.cast_mul]
      exact mul_le_mul_of_nonpos_right hr hn)

theorem fused_le {L R D S seed : ℤ} {x : ℝ} (hd : 0 < D) (hs : 0 ≤ S)
    (hx : 0 ≤ x) (hl : L ≤ x * D) (hr : x * D ≤ R)
    {a b : List ℤ} (h : List.Forall₂ (· ≤ ·) a b) (tail : List ℤ)
    (ht : (seed : ℝ) ≤ S * value x tail) :
    (fused L R D S seed a : ℝ) ≤ S * value x (b ++ tail) := by
  induction h with
  | nil => exact ht
  | @cons i j l k hij _ ih =>
    simp only [List.cons_append, fused, value, Int.cast_add, Int.cast_mul]
    rw [mul_add, mul_left_comm (S : ℝ) x]
    exact add_le_add (mul_le_mul_of_nonneg_left (by exact_mod_cast hij)
      (by exact_mod_cast hs)) ((floor_step hd hl hr _).trans
        (mul_le_mul_of_nonneg_left ih hx))

theorem certified_margin {L R seed : ℤ} {x : ℝ}
    (hx : 0 ≤ x) (hl : L ≤ x * 1000) (hr : x * 1000 ≤ R)
    {a b : List ℤ} (h : List.Forall₂ (· ≤ ·) a b) (tail : List ℤ)
    (ht : (seed : ℝ) ≤ 10000 * value x tail)
    (hz : 10 < fused L R 1000 10000 seed a) :
    1/1000 < value x (b ++ tail) := by
  have hb := fused_le (D := 1000) (S := 10000) (seed := seed) (by decide) (by decide)
    hx (by simpa using hl) (by simpa using hr) h tail (by simpa using ht)
  have hz' : (10 : ℝ) < fused L R 1000 10000 seed a := by exact_mod_cast hz
  norm_num at hb
  linarith

#print axioms floor_step
#print axioms fused_le
#print axioms certified_margin

end BSD.Horner
