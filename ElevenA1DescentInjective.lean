module

public import ElevenA1DescentMap
public import RationalTwoDescentKernel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The kernel of the 11a1 descent map

The completed cubic already computed for this model supplies the norm
identity needed to prove injection on rational points modulo doubles.
-/

@[expose] public section

namespace BSD.ElevenA1

open BSD.TwoDescent

local instance : (model ℚ).toAffine.IsElliptic :=
  ⟨isUnit_iff_ne_zero.mpr (by
    change (model ℚ).Δ ≠ 0
    rw [← map_model (Int.castRingHom ℚ), WeierstrassCurve.map_Δ, discriminant]
    norm_num)⟩

private theorem norm_matches_completed (t : ℚ) :
    Algebra.norm ℚ (algebraMap ℚ DescentField t - descentAlpha) =
      t ^ 3 + completedA (model ℚ).toAffine * t ^ 2 + completedB (model ℚ).toAffine * t +
        completedC (model ℚ).toAffine := by
  rw [norm_subAlpha]
  norm_num [completedA, completedB, completedC, model]
  ring

theorem descentMap_eq_one_iff_exists_double (P : RationalPoints) :
    descentMap (Multiplicative.ofAdd P) = 1 ↔ ∃ Q : RationalPoints, Q + Q = P :=
  pointSquareClass_eq_one_iff_exists_double (model ℚ).toAffine descentBasis descentAlpha
    descentAlpha_not_rational descentAlpha_mapped_root norm_matches_completed P

theorem descentOnQuotient_injective : Function.Injective descentOnQuotient :=
  pointSquareClassOnQuotient_injective (model ℚ).toAffine descentBasis descentAlpha
    descentAlpha_not_rational descentAlpha_mapped_root norm_matches_completed

#print axioms descentMap_eq_one_iff_exists_double
#print axioms descentOnQuotient_injective

end BSD.ElevenA1
