module

public import ElevenA1NormCoverSound
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Norm approximation by an element with integer coordinates

Rounding each rational coordinate locates a box of the centered fundamental
cube. A certified translate of that box makes the absolute norm less than one.
-/

@[expose] public section

namespace BSD.ElevenA1

open NormCover

private theorem rational_cell (x : ℚ) : ∃ q : ℤ, ∃ i : Fin 16,
    ∀ s : Fin 3, (box i s).Contains (32 * (x - (q : ℚ) + (shiftValue s : ℚ))) := by
  let q := Int.floor (x + 1 / 2)
  let r := x - (q : ℚ)
  have hlo : -1 / 2 ≤ r := by
    have h := Int.floor_le (x + 1 / 2)
    dsimp only [r, q]
    linarith
  have hhi : r < 1 / 2 := by
    have h := Int.lt_floor_add_one (x + 1 / 2)
    dsimp only [r, q]
    linarith
  let n := Int.floor (16 * (r + 1 / 2))
  have hn₀ : 0 ≤ n := Int.floor_nonneg.2 (by linarith)
  have hn₁₆ : n < 16 := Int.floor_lt.2 (by norm_num; linarith)
  let i : Fin 16 := ⟨n.toNat, by omega⟩
  have hi : (i.val : ℚ) = (n : ℚ) := by
    have h : (i.val : ℤ) = n := Int.toNat_of_nonneg hn₀
    exact_mod_cast h
  have h₁ : (n : ℚ) ≤ 16 * (r + 1 / 2) := Int.floor_le _
  have h₂ : 16 * (r + 1 / 2) < (n : ℚ) + 1 := Int.lt_floor_add_one _
  refine ⟨q, i, fun s => ?_⟩
  change (box i s).Contains (32 * (r + (shiftValue s : ℚ)))
  simp only [Bounds.Contains, box, Int.cast_add, Int.cast_mul, Int.cast_sub,
    Int.cast_ofNat, Int.cast_natCast, hi]
  exact ⟨by linarith [h₁], by linarith [h₂]⟩

/-- Every field element can be approximated by an integer-coordinate element
with error of absolute norm strictly less than one. -/
theorem exists_norm_approximation (z : DescentField) : ∃ A B C : ℤ,
    |Algebra.norm ℚ (z - orderCoordinates (A : ℚ) (B : ℚ) (C : ℚ))| < 1 := by
  obtain ⟨a, b, c, rfl⟩ := exists_orderCoordinates z
  obtain ⟨A, i, hA⟩ := rational_cell a
  obtain ⟨B, j, hB⟩ := rational_cell b
  obtain ⟨C, k, hC⟩ := rational_cell c
  obtain ⟨u, v, w, hg⟩ := has_good_shift i j k
  let r := a - (A : ℚ) + (shiftValue u : ℚ)
  let s := b - (B : ℚ) + (shiftValue v : ℚ)
  let t := c - (C : ℚ) + (shiftValue w : ℚ)
  let bounds := normBounds (box i u) (box j v) (box k w)
  change (-32768 : ℤ) < bounds.lo ∧ bounds.hi < 32768 at hg
  have hcontains : bounds.Contains (orderNormForm (32 * r) (32 * s) (32 * t)) :=
    normBounds_contains (hA u) (hB v) (hC w)
  have hlow : (-32768 : ℚ) < (bounds.lo : ℚ) := by exact_mod_cast hg.1
  have hhigh : (bounds.hi : ℚ) < 32768 := by exact_mod_cast hg.2
  have hscale : orderNormForm (32 * r) (32 * s) (32 * t) = 32768 * orderNormForm r s t := by
    unfold orderNormForm
    ring
  have hh : (-32768 : ℚ) < 32768 * orderNormForm r s t ∧ 32768 * orderNormForm r s t < 32768 := by
    rw [← hscale]
    exact ⟨hlow.trans_le hcontains.1, hcontains.2.trans_lt hhigh⟩
  refine ⟨A - shiftValue u, B - shiftValue v, C - shiftValue w, ?_⟩
  have hcoords : orderCoordinates a b c - orderCoordinates ((A - shiftValue u : ℤ) : ℚ)
      ((B - shiftValue v : ℤ) : ℚ) ((C - shiftValue w : ℤ) : ℚ) = orderCoordinates r s t := by
    simp only [orderCoordinates_eq, r, s, t, Int.cast_sub, map_add, map_sub]
    ring
  rw [hcoords, norm_eq_orderNormForm]
  exact abs_lt.2 ⟨by linarith [hh.1], by linarith [hh.2]⟩

#print axioms exists_norm_approximation

end BSD.ElevenA1
