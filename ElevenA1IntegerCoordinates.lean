module

public import ElevenA1PrincipalIdeals

/-!
# The integral basis and evaluation at the generator

The integer coordinate description gives a `ℤ` basis of the ring of integers.
Reduction maps out of the ring are consequently determined by the image of θ.
-/

@[expose] public section

namespace BSD.ElevenA1

open Module

noncomputable def integerTheta : DescentIntegers :=
  ⟨descentTheta, (mem_integralClosure_iff ℤ DescentField).2 descentTheta_integral⟩

@[simp] theorem coe_integerTheta : (integerTheta : DescentField) = descentTheta := rfl

theorem integerTheta_relation : integerTheta ^ 3 - 2 * integerTheta ^ 2 + 2 = 0 := by
  apply Subtype.ext
  exact descentTheta_relation

noncomputable def integerCoordinates (a b c : ℤ) : DescentIntegers :=
  ⟨orderCoordinates (a : ℚ) (b : ℚ) (c : ℚ),
    (mem_integralClosure_iff ℤ DescentField).2
      ((isIntegral_iff_hasIntegralCoordinates _).2 ⟨a, b, c, rfl⟩)⟩

@[simp] theorem coe_integerCoordinates (a b c : ℤ) :
    (integerCoordinates a b c : DescentField) = orderCoordinates (a : ℚ) (b : ℚ) (c : ℚ) := rfl

theorem integerCoordinates_expression (a b c : ℤ) :
    integerCoordinates a b c = (a : DescentIntegers) + b * integerTheta + c * integerTheta ^ 2 := by
  apply Subtype.ext
  change orderCoordinates (a : ℚ) (b : ℚ) (c : ℚ) =
    (a : DescentField) + (b : DescentField) * descentTheta + (c : DescentField) * descentTheta ^ 2
  simp only [orderCoordinates_eq, map_intCast]

theorem exists_integerCoordinates (z : DescentIntegers) :
    ∃ a b c : ℤ, integerCoordinates a b c = z := by
  obtain ⟨a, b, c, h⟩ := (isIntegral_iff_hasIntegralCoordinates (z : DescentField)).1 z.property
  exact ⟨a, b, c, Subtype.ext h⟩

theorem map_integerCoordinates {R : Type*} [Ring R] (f : DescentIntegers →+* R) (a b c : ℤ) :
    f (integerCoordinates a b c) = (a : R) + (b : R) * f integerTheta + (c : R) * f integerTheta ^ 2 := by
  rw [integerCoordinates_expression, map_add, map_add, map_mul, map_mul, map_pow]
  simp only [map_intCast]

noncomputable def integerCoordinatesLinear : (Fin 3 → ℤ) →ₗ[ℤ] DescentIntegers where
  toFun v := integerCoordinates (v 0) (v 1) (v 2)
  map_add' v w := by
    apply Subtype.ext
    simpa only [Pi.add_apply, Int.cast_add, Subalgebra.coe_add, coe_integerCoordinates] using
      orderCoordinates_add (v 0 : ℚ) (v 1 : ℚ) (v 2 : ℚ) (w 0 : ℚ) (w 1 : ℚ) (w 2 : ℚ)
  map_smul' n v := by
    apply Subtype.ext
    change (integerCoordinates (n * v 0) (n * v 1) (n * v 2) : DescentField) =
      ((n • integerCoordinates (v 0) (v 1) (v 2) : DescentIntegers) : DescentField)
    have hn : ((n : DescentIntegers) : DescentField) = (n : DescentField) :=
      map_intCast (integralClosure ℤ DescentField).val n
    simpa only [zsmul_eq_mul, Int.cast_mul, Subalgebra.coe_mul,
      coe_integerCoordinates, map_intCast, hn] using
      orderCoordinates_scale (n : ℚ) (v 0 : ℚ) (v 1 : ℚ) (v 2 : ℚ)

theorem integerCoordinatesLinear_bijective : Function.Bijective integerCoordinatesLinear := by
  constructor
  · intro v w h
    have h' := congrArg (fun t : DescentIntegers => (t : DescentField)) h
    change orderCoordinates (v 0 : ℚ) (v 1 : ℚ) (v 2 : ℚ) =
      orderCoordinates (w 0 : ℚ) (w 1 : ℚ) (w 2 : ℚ) at h'
    funext i
    have hcases : i = 0 ∨ i = 1 ∨ i = 2 := (by decide : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2) i
    rcases hcases with e | e | e <;> subst i
    · have he := congrArg (fun t : DescentField => descentBasis.repr t 0) h'
      simpa [orderCoordinates] using he
    · have he := congrArg (fun t : DescentField => descentBasis.repr t 1) h'
      simpa [orderCoordinates] using he
    · have he := congrArg (fun t : DescentField => descentBasis.repr t 2) h'
      simpa [orderCoordinates] using he
  · intro z
    obtain ⟨a, b, c, h⟩ := exists_integerCoordinates z
    exact ⟨![a, b, c], h⟩

/-- The integral basis corresponding to the power basis over ℚ. -/
noncomputable def integerBasis : Basis (Fin 3) ℤ DescentIntegers :=
  Basis.ofEquivFun (LinearEquiv.ofBijective integerCoordinatesLinear integerCoordinatesLinear_bijective).symm

instance : Module.Free ℤ DescentIntegers := Module.Free.of_basis integerBasis

instance : Module.Finite ℤ DescentIntegers := Module.Finite.of_basis integerBasis

#print axioms integerTheta_relation
#print axioms map_integerCoordinates
#print axioms integerBasis

end BSD.ElevenA1
