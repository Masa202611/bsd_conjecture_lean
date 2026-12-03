module

public import ElevenA1IntegerRing
public import ElevenA1NormApproximation
public import Mathlib.RingTheory.ClassGroup.Basic
public import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.Polynomial.RationalRoot

/-!
# The integer ring of the 11a1 descent field is principal

In a nonzero ideal, minimize the positive absolute norm. The rational
approximation theorem divides every element by the minimizer with zero
remainder, since any nonzero remainder would have smaller absolute norm.
-/

@[expose] public section

namespace BSD.ElevenA1

abbrev DescentIntegers := ↥(integralClosure ℤ DescentField)

private theorem abs_norm_eq_nat (z : DescentIntegers) :
    ∃ n : ℕ, |Algebra.norm ℚ (z : DescentField)| = (n : ℚ) := by
  have hz := (mem_integralClosure_iff ℤ DescentField).1 z.property
  obtain ⟨k, hk⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral (Algebra.isIntegral_norm ℚ hz)
  have h : (k : ℚ) = Algebra.norm ℚ (z : DescentField) := by
    simpa only [algebraMap_int_eq, Int.coe_castRingHom] using hk
  exact ⟨k.natAbs, by rw [← h, Nat.cast_natAbs, Int.cast_abs]⟩

/-- Every ideal of the ring of integers in the descent field is principal. -/
theorem descentIntegers_isPrincipalIdealRing : IsPrincipalIdealRing DescentIntegers := by
  classical
  constructor
  intro I
  by_cases hI : I = ⊥
  · subst I
    infer_instance
  let admissible (n : ℕ) := ∃ d : DescentIntegers, d ∈ I ∧ d ≠ 0 ∧
    |Algebra.norm ℚ (d : DescentField)| = (n : ℚ)
  have hex : ∃ n : ℕ, admissible n := by
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
    obtain ⟨n, hn⟩ := abs_norm_eq_nat x
    exact ⟨n, x, hx, hx0, hn⟩
  obtain ⟨d, hd, hd0, hn⟩ := Nat.find_spec hex
  have hdK : (d : DescentField) ≠ 0 := fun h => hd0 (Subtype.ext h)
  refine ⟨⟨d, le_antisymm ?_ ((Ideal.span_singleton_le_iff_mem I).2 hd)⟩⟩
  intro x hx
  obtain ⟨A, B, C, hApprox⟩ := exists_norm_approximation ((x : DescentField) / (d : DescentField))
  let q : DescentIntegers := ⟨orderCoordinates (A : ℚ) (B : ℚ) (C : ℚ),
    (mem_integralClosure_iff ℤ DescentField).2
      ((isIntegral_iff_hasIntegralCoordinates _).2 ⟨A, B, C, rfl⟩)⟩
  let r : DescentIntegers := x - d * q
  have hr : r ∈ I := I.sub_mem hx (by rw [mul_comm]; exact I.mul_mem_left q hd)
  have hr0 : r = 0 := by
    by_contra hnonzero
    have hfactor : (r : DescentField) = (d : DescentField) *
        ((x : DescentField) / (d : DescentField) - (q : DescentField)) := by
      change (x : DescentField) - (d : DescentField) * (q : DescentField) = _
      rw [mul_sub, ← mul_div_assoc, mul_comm (d : DescentField) (x : DescentField),
        mul_div_cancel_right₀ _ hdK]
    have hpos : 0 < |Algebra.norm ℚ (d : DescentField)| :=
      abs_pos.mpr ((Algebra.norm_ne_zero_iff_of_basis descentBasis).2 hdK)
    have hlt : |Algebra.norm ℚ (r : DescentField)| < |Algebra.norm ℚ (d : DescentField)| := by
      rw [hfactor, map_mul, abs_mul]
      exact mul_lt_of_lt_one_right hpos hApprox
    obtain ⟨m, hm⟩ := abs_norm_eq_nat r
    have hmin := Nat.find_min' hex (show admissible m from ⟨r, hr, hnonzero, hm⟩)
    rw [hm, hn] at hlt
    exact (not_lt_of_ge hmin) (by exact_mod_cast hlt)
  exact (Ideal.mem_span_singleton).2 ⟨q, sub_eq_zero.mp hr0⟩

/-- The class number of the cubic descent field is one. -/
theorem descent_class_number_eq_one : Nat.card (ClassGroup DescentIntegers) = 1 := by
  let _ : IsPrincipalIdealRing DescentIntegers := descentIntegers_isPrincipalIdealRing
  rw [Nat.card_eq_fintype_card]
  exact card_classGroup_eq_one

#print axioms descentIntegers_isPrincipalIdealRing
#print axioms descent_class_number_eq_one

end BSD.ElevenA1
