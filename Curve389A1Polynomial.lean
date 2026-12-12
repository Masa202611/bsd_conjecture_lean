module

public import BSDHornerBound
import Mathlib.Tactic.NormNum

/-! Exact bounds for a candidate degree-63 polynomial. The connection
to a modular form is a separate approximation problem. -/

@[expose] public section
namespace BSD.Curve389A1

open Horner

def candidate64 : List ℤ :=
  [1, -2, -2, 2, -3, 4, -5, 0, 1, 6, -4, -4, -3, 10, 6, -4,
   -6, -2, 5, -6, 10, 8, -4, 0, 4, 6, 4, -10, -6, -12, 4, 8,
   8, 12, 15, 2, -8, -10, 6, 0, -3, -20, 12, -8, -3, 8, -2, 8,
   18, -8, 12, -6, -6, -8, 12, 0, -10, 12, 3, 12, -8, -8, -5, -8]

noncomputable def prefix64 (x : ℝ) := value x candidate64

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem exact_bounds :
    value (2 / 5 : ℚ) candidate64 < -(1 / 25) ∧
    upper (3 / 4) (weights 1 candidate64.tail) < -(1 / 3) := by
  decide +kernel

theorem prefix64_test : prefix64 (2 / 5) < -(1 / 25) := by
  have h := (Rat.cast_lt (K := ℝ)).mpr exact_bounds.1
  rw [← value_cast] at h
  norm_num at h
  exact h

theorem prefix64_deriv {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 3/4) :
    deriv prefix64 x < -(1 / 3) := by
  have h := (Rat.cast_lt (K := ℝ)).mpr exact_bounds.2
  have ht := (value_le_upper (b := 3 / 4) hx (by norm_num; exact hx')
    (weights 1 candidate64.tail)).trans_lt h
  rw [show deriv prefix64 x = _ from (derivative x candidate64).deriv]
  norm_num at ht
  exact ht

#print axioms exact_bounds
#print axioms prefix64_test
#print axioms prefix64_deriv

end BSD.Curve389A1
