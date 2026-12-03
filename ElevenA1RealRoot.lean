module

public import ElevenA1OrderNorm
import Mathlib.Tactic.Linarith

/-!
# Uniqueness of the real root of the cubic descent polynomial

The descent field has at most one real embedding. This is the bound on the number of
real places needed to compute the unit rank of the cubic field.
-/

@[expose] public section

namespace BSD.ElevenA1

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

private theorem negative_of_cubic_root {t : F} (h : t ^ 3 - 2 * t ^ 2 + 2 = 0) : t < 0 := by
  by_contra! ht
  have he : t ^ 3 - 2 * t ^ 2 + 2 =
      (t - 4 / 3) ^ 2 * (t + 2 / 3) + 22 / 27 := by ring
  have hpos : 0 < (t - 4 / 3) ^ 2 * (t + 2 / 3) + 22 / 27 := by positivity
  exact (ne_of_gt hpos) (he.symm.trans h)

private theorem cubic_lt_of_lt_of_negative {s t : F} (hst : s < t) (ht : t < 0) :
    s ^ 3 - 2 * s ^ 2 + 2 < t ^ 3 - 2 * t ^ 2 + 2 := by
  have hs := hst.trans ht
  have hst₀ : 0 ≤ t * s := mul_nonneg_of_nonpos_of_nonpos ht.le hs.le
  have hsum : t + s < 0 := add_neg ht hs
  have hp : 0 < t ^ 2 + t * s + s ^ 2 - 2 * (t + s) := by
    linarith [sq_nonneg t, sq_nonneg s]
  have hpos := mul_pos (sub_pos.mpr hst) hp
  have he : (t - s) * (t ^ 2 + t * s + s ^ 2 - 2 * (t + s)) =
      (t ^ 3 - 2 * t ^ 2 + 2) - (s ^ 3 - 2 * s ^ 2 + 2) := by ring
  rwa [he, sub_pos] at hpos

theorem eq_of_real_descent_cubic_roots {s t : F}
    (hs : s ^ 3 - 2 * s ^ 2 + 2 = 0) (ht : t ^ 3 - 2 * t ^ 2 + 2 = 0) : s = t := by
  rcases lt_trichotomy s t with hlt | heq | hgt
  · have h := cubic_lt_of_lt_of_negative hlt (negative_of_cubic_root ht)
    rw [hs, ht] at h
    exact (lt_irrefl _ h).elim
  · exact heq
  · have h := cubic_lt_of_lt_of_negative hgt (negative_of_cubic_root hs)
    rw [hs, ht] at h
    exact (lt_irrefl _ h).elim

/-- In particular, the cubic descent field embeds into the reals in at most one way. -/
theorem subsingleton_descentField_to_orderedField : Subsingleton (DescentField →+* F) := by
  constructor
  intro f g
  have root (φ : DescentField →+* F) :
      (φ descentTheta) ^ 3 - 2 * (φ descentTheta) ^ 2 + 2 = 0 := by
    simpa only [map_sub, map_add, map_mul, map_pow, map_ofNat, map_zero] using
      congrArg (fun z => φ z) descentTheta_relation
  have ht := eq_of_real_descent_cubic_roots (root f) (root g)
  have hQ (a : ℚ) : f (algebraMap ℚ DescentField a) = g (algebraMap ℚ DescentField a) := by
    change (f.comp (algebraMap ℚ DescentField)) a = (g.comp (algebraMap ℚ DescentField)) a
    rw [Subsingleton.elim (f.comp (algebraMap ℚ DescentField)) (g.comp (algebraMap ℚ DescentField))]
  apply RingHom.ext
  intro z
  obtain ⟨a, b, c, rfl⟩ := exists_orderCoordinates z
  simp only [orderCoordinates_eq, map_add, map_mul, map_pow, hQ, ht]

#print axioms eq_of_real_descent_cubic_roots
#print axioms subsingleton_descentField_to_orderedField

end BSD.ElevenA1
