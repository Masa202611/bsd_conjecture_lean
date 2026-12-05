module

public import BSDCyclicFive
public import Mathlib.Algebra.DualNumber
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! A control for loss of first-order information at a cyclic layer of degree five. -/

@[expose] public section

namespace BSD.CyclicFive

open Polynomial TrivSqZeroExt
open scoped DualNumber Matrix

noncomputable section

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

local notation "F₅" => ZMod 5
local notation "A₅" => PadicInt 5
local notation "R₅" => GroupRing A₅

/-- The two 5-adic components admit exactly one integral lift when their
images in the common residue field agree. -/
theorem padic_components_existUnique_iff (a : PadicInt 5) (b : Cyclotomic (PadicInt 5)) :
    (∃! x : GroupRing (PadicInt 5), augmentation x = a ∧ cyclotomicComponent x = b) ↔
      Ideal.Quotient.mk (Ideal.span ({(5 : PadicInt 5)} : Set (PadicInt 5))) a = cyclotomicResidue b := by
  constructor
  · rintro ⟨x, hx, _⟩
    exact (components_exist_iff a b).mp ⟨x, hx⟩
  · intro h
    obtain ⟨x, hx⟩ := (components_exist_iff a b).mpr h
    refine ⟨x, hx, fun y hy => ?_⟩
    have hFive : ∀ z : PadicInt 5, 5 * z = 0 → z = 0 :=
      fun _ hz => (mul_eq_zero.mp hz).resolve_left (by norm_num)
    exact components_injective hFive (Prod.ext (hy.1.trans hx.1.symm) (hy.2.trans hx.2.symm))

/-- Integral components need not satisfy the compatibility condition. -/
theorem padic_components_two_one_do_not_lift :
    ¬ ∃ x : GroupRing (PadicInt 5), augmentation x = 2 ∧ cyclotomicComponent x = 1 := by
  intro h
  have hEq := (components_exist_iff (2 : PadicInt 5) 1).mp h
  rw [map_one, ← map_one (Ideal.Quotient.mk (Ideal.span ({(5 : PadicInt 5)} : Set (PadicInt 5)))),
    Ideal.Quotient.eq] at hEq
  have hIdeal : RingHom.ker (PadicInt.toZMod (p := 5)) =
      Ideal.span ({(5 : PadicInt 5)} : Set (PadicInt 5)) := by
    rw [PadicInt.ker_toZMod]
    exact PadicInt.maximalIdeal_eq_span_p (p := 5)
  rw [← hIdeal] at hEq
  have hz : PadicInt.toZMod ((2 : PadicInt 5) - 1) = 0 := hEq
  rw [map_sub, map_ofNat, map_one] at hz
  exact (by decide : (2 : ZMod 5) - 1 ≠ 0) hz

/-- The first-order specialization reduces coefficients modulo five and
sends the cyclic generator to `1 + ε`. -/
def firstJet : R₅ →+* DualNumber F₅ := by
  have hF : (5 : F₅) = 0 := by decide
  have hFive : (5 : DualNumber F₅) = 0 := by
    simpa only [map_ofNat, map_zero] using
      congrArg (algebraMap F₅ (DualNumber F₅)) hF
  refine AdjoinRoot.lift ((algebraMap F₅ (DualNumber F₅)).comp PadicInt.toZMod) (1 + ε) ?_
  have hRel : (1 + ε : DualNumber F₅) ^ 5 - 1 = 0 := by
    calc
      _ = (5 : DualNumber F₅) * ε + (ε : DualNumber F₅) ^ 2 *
          (10 + 10 * ε + 5 * ε ^ 2 + ε ^ 3) := by ring
      _ = 0 := by simp [hFive]
  simpa [generatorRelation] using hRel

/-- The augmentation parameter. -/
def parameter : R₅ := AdjoinRoot.root (generatorRelation A₅) - 1

def diagonalControl : Matrix (Fin 2) (Fin 2) R₅ := !![5, 0; 0, 5]

def upperControl : Matrix (Fin 2) (Fin 2) R₅ := !![5, parameter; 0, 5]

private theorem firstJet_parameter : firstJet parameter = ε := by
  rw [parameter, map_sub, map_one, firstJet, AdjoinRoot.lift_root, add_sub_cancel_left]

private theorem firstJet_five : firstJet 5 = 0 := by
  rw [map_ofNat]
  simpa only [map_ofNat, map_zero] using
    congrArg (algebraMap F₅ (DualNumber F₅)) (show (5 : F₅) = 0 by decide)

/-- The two differentials give exactly the same determinant. -/
theorem controls_det : diagonalControl.det = 25 ∧ upperControl.det = 25 := by
  norm_num [diagonalControl, upperControl, Matrix.det_fin_two_of]

/-- The specialized matrices agree, so their augmented cokernels agree. -/
theorem controls_augmentation :
    diagonalControl.map augmentation = upperControl.map augmentation := by
  have ht : augmentation parameter = (0 : A₅) := by
    rw [parameter, map_sub, map_one, augmentation, AdjoinRoot.lift_root, sub_self]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [diagonalControl, upperControl, ht]

/-- The coefficient of ε is the first differential on the mod-five
augmentation homology for these controls, whose constant matrices vanish. -/
theorem controls_first_order :
    (diagonalControl.map firstJet).map snd = (0 : Matrix (Fin 2) (Fin 2) F₅) ∧
      (upperControl.map firstJet).map snd = !![0, 1; 0, 0] := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [diagonalControl, upperControl, firstJet_five, firstJet_parameter]

#print axioms controls_det
#print axioms controls_augmentation
#print axioms controls_first_order
#print axioms padic_components_existUnique_iff
#print axioms padic_components_two_one_do_not_lift

end

end BSD.CyclicFive
