module

public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Int.Basic

/-!
# A finite norm cover for the 11a1 descent field

Divide the centered fundamental cube into `16³` boxes. Endpoints are scaled
by 32, and the homogeneous cubic is scaled by `32³`. Each box has a translate
whose interval norm bounds are strictly between `-32³` and `32³`.
-/

@[expose] public section

namespace BSD.ElevenA1.NormCover

structure Bounds where
  lo : ℤ
  hi : ℤ

namespace Bounds

def add (a b : Bounds) : Bounds := ⟨a.lo + b.lo, a.hi + b.hi⟩

def scale (k : ℤ) (a : Bounds) : Bounds := ⟨min (k * a.lo) (k * a.hi), max (k * a.lo) (k * a.hi)⟩

def mul (a b : Bounds) : Bounds :=
  ⟨min (min (a.lo * b.lo) (a.lo * b.hi)) (min (a.hi * b.lo) (a.hi * b.hi)),
    max (max (a.lo * b.lo) (a.lo * b.hi)) (max (a.hi * b.lo) (a.hi * b.hi))⟩

def sq (a : Bounds) : Bounds :=
  ⟨if a.lo ≤ 0 ∧ 0 ≤ a.hi then 0 else min (a.lo ^ 2) (a.hi ^ 2), max (a.lo ^ 2) (a.hi ^ 2)⟩

def cube (a : Bounds) : Bounds := ⟨a.lo ^ 3, a.hi ^ 3⟩

end Bounds

/-- The interval expression for the cubic norm in the basis `(1, θ, θ²)`. -/
def normBounds (a b c : Bounds) : Bounds :=
  (((((((a.cube.add ((a.sq.mul b).scale 2)).add ((a.sq.mul c).scale 4)).add
    (((a.mul b).mul c).scale 6)).add ((a.mul c.sq).scale 8)).add (b.cube.scale (-2))).add
    ((b.sq.mul c).scale (-4))).add (c.cube.scale 4))

/-- The indices try the zero shift first, followed by -1 and +1. -/
def shiftValue (s : Fin 3) : ℤ :=
  if s = 0 then 0 else if s = 1 then -1 else 1

def box (i : Fin 16) (s : Fin 3) : Bounds :=
  let l : ℤ := 2 * (i.val : ℤ) - 16 + 32 * shiftValue s
  ⟨l, l + 2⟩

def good (i j k : Fin 16) (u v w : Fin 3) : Prop :=
  let n := normBounds (box i u) (box j v) (box k w)
  (-32768 : ℤ) < n.lo ∧ n.hi < 32768

instance (i j k : Fin 16) (u v w : Fin 3) : Decidable (good i j k u v w) := by
  unfold good
  infer_instance

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3000000 in
/-- All 4096 boxes have a translate with norm bound less than one. -/
theorem has_good_shift : ∀ i j k : Fin 16, ∃ u v w : Fin 3, good i j k u v w := by
  decide +kernel

#print axioms has_good_shift

end BSD.ElevenA1.NormCover
