module

public import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.NormNum

/-! Two coordinate charts for the exponent of the eta-square multiplier. -/

@[expose] public section

namespace BSD.ElevenA1

/-- Use the lower-left entry when it is a unit modulo 3 or 4.
Otherwise left multiplication by S puts the upper-left entry in its place. -/
def phaseChart {n : ℕ} [NeZero n] (a b c d : ZMod n) : ZMod n :=
  if c * c = 1 then c * (a + d - 3) else a * (b - c - 3) + 3

/-- Left S and T translate the phase, while reflection negates it. -/
def PhaseLaws (n : ℕ) [NeZero n] : Prop :=
  ∀ a b c d : ZMod n, a * d - b * c = 1 →
    phaseChart (-c) (-d) a b = phaseChart a b c d - 3 ∧
    phaseChart (a + c) (b + d) c d = phaseChart a b c d + 1 ∧
    phaseChart a (-b) (-c) d = -phaseChart a b c d

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem phaseLaws_three : PhaseLaws 3 := by
  unfold PhaseLaws
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem phaseLaws_four : PhaseLaws 4 := by
  unfold PhaseLaws
  decide +kernel

#print axioms phaseLaws_three
#print axioms phaseLaws_four

end BSD.ElevenA1
