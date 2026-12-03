module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Square classes for 2-descent

An element of a commutative group represents the identity class precisely
when it is a square. This applies in particular to the units of a field.
-/

@[expose] public section

namespace BSD.TwoDescent

variable (G : Type*) [CommGroup G]

/-- The quotient of a commutative group by the subgroup of squares. -/
abbrev SquareClasses := G ⧸ (powMonoidHom (α := G) 2).range

/-- The class of an element modulo squares. -/
def squareClass : G →* SquareClasses G :=
  QuotientGroup.mk' _

theorem squareClass_eq_one_iff (u : G) : squareClass G u = 1 ↔ ∃ v : G, v ^ 2 = u :=
  (QuotientGroup.eq_one_iff u).trans MonoidHom.mem_range

theorem squareClass_pow_two (c : SquareClasses G) : c ^ 2 = 1 := by
  obtain ⟨u, rfl⟩ := QuotientGroup.mk'_surjective ((powMonoidHom (α := G) 2).range) c
  change squareClass G u ^ 2 = 1
  rw [← map_pow]
  exact (squareClass_eq_one_iff G _).2 ⟨u, rfl⟩

/-- If the product of three representatives is a square, the third class
is the product of the first two classes. -/
theorem squareClass_third_of_product_eq_one (u v w : G)
    (h : squareClass G (u * v * w) = 1) :
    squareClass G w = squareClass G u * squareClass G v := by
  rw [map_mul, map_mul] at h
  calc
    squareClass G w = (squareClass G u * squareClass G v) *
        ((squareClass G u * squareClass G v) * squareClass G w) := by
      rw [← mul_assoc, ← pow_two, squareClass_pow_two, one_mul]
    _ = squareClass G u * squareClass G v := by rw [h, mul_one]

/-- A square identity in a field gives a square identity in its units. -/
theorem squareClass_units_eq_one_of_coe_eq_sq {K : Type*} [Field K] (u : Kˣ) {z : K}
    (h : (u : K) = z ^ 2) : squareClass Kˣ u = 1 := by
  have hz : z ≠ 0 := by
    intro hz
    apply Units.ne_zero u
    rw [h, hz, zero_pow (by decide : (2 : ℕ) ≠ 0)]
  refine (squareClass_eq_one_iff Kˣ u).2 ⟨Units.mk0 z hz, Units.ext ?_⟩
  simpa only [Units.val_pow_eq_pow_val, Units.val_mk0] using h.symm

#print axioms squareClass_eq_one_iff
#print axioms squareClass_third_of_product_eq_one
#print axioms squareClass_units_eq_one_of_coe_eq_sq

end BSD.TwoDescent
