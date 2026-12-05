module

public import SparsePeriodCertificate
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Tactic.Abel

/-!
# The winding-symbol relation at level 389

The relation rows are computed here from projective bottom rows, continued
fractions, and the three representatives of `T₂`. The stored integers are
the only data taken from the rational elimination script. Their linear
combination is checked against the computed rows by the Lean kernel.
-/

@[expose] public section

namespace BSD.Curve389A1

open SparsePeriodCertificate

def powMod389 (base : ℤ) : ℕ → ℕ → ℤ
  | 0, _ => 1
  | fuel + 1, exponent =>
    if exponent = 0 then 1 else
      let half := powMod389 base fuel (exponent / 2)
      let square := half * half % 389
      if exponent % 2 = 0 then square else base * square % 389

def projectiveIndex (c d : ℤ) : Option ℕ :=
  let reduced := c % 389
  if reduced = 0 then
    if d % 389 = 0 then none else some 389
  else
    let inverse := powMod389 reduced 9 387
    if reduced * inverse % 389 = 1 then some ((d * inverse % 389).toNat) else none

def convergentPath : ℕ → ℤ → ℤ → (ℤ × ℤ) → (ℤ × ℤ) → Option (Row × (ℤ × ℤ))
  | 0, _, _, _, _ => none
  | fuel + 1, numerator, denominator, previous, current =>
    if denominator = 0 then some ([], current) else do
      let q := numerator / denominator
      let next := (q * current.1 + previous.1, q * current.2 + previous.2)
      let det := next.1 * current.2 - current.1 * next.2
      if det = 1 ∨ det = -1 then
        let index ← projectiveIndex (det * next.2) current.2
        let (tail, endpoint) ← convergentPath fuel denominator (numerator % denominator) current next
        pure ((index, 1) :: tail, endpoint)
      else none

/-- Nonzero homogeneous representatives of the same rational cusp. -/
abbrev SameCusp (a b : ℤ × ℤ) : Prop :=
  a ≠ (0, 0) ∧ b ≠ (0, 0) ∧ a.1 * b.2 = a.2 * b.1

def fromInfinity (point : ℤ × ℤ) : Option Row := do
  let (row, endpoint) ← convergentPath 24 point.1 point.2 (0, 1) (1, 0)
  if SameCusp endpoint point then some row else none

def path (start finish : ℤ × ℤ) : Option Row := do
  let a ← fromInfinity start
  let b ← fromInfinity finish
  pure (b ++ scale (-1) a)

/-- A period label represents any oriented determinant-one edge with that
projective bottom row. A determinant-minus-one edge is reoriented by changing
the sign of its final homogeneous representative. -/
def EdgePeriods {R : Type*} [Ring R] (potential : ℤ × ℤ → R) (period : ℕ → R) : Prop :=
  ∀ start finish : ℤ × ℤ,
    let det := finish.1 * start.2 - start.1 * finish.2
    det = 1 ∨ det = -1 → ∀ i, projectiveIndex (det * finish.2) start.2 = some i →
      period i = potential finish - potential start

private theorem evaluate_convergentPath {R : Type*} [Ring R] {potential : ℤ × ℤ → R}
    {period : ℕ → R} (hEdge : EdgePeriods potential period)
    {fuel : ℕ} {numerator denominator : ℤ} {previous current : ℤ × ℤ}
    {row : Row} {endpoint : ℤ × ℤ}
    (hPath : convergentPath fuel numerator denominator previous current = some (row, endpoint)) :
    evaluate period row = potential endpoint - potential current := by
  induction fuel generalizing numerator denominator previous current row endpoint with
  | zero => simp [convergentPath] at hPath
  | succ fuel ih =>
    by_cases hDen : denominator = 0
    · have hPair : [] = row ∧ current = endpoint := by simpa [convergentPath, hDen] using hPath
      rcases hPair with ⟨rfl, rfl⟩
      simp [evaluate]
    let q := numerator / denominator
    let next := (q * current.1 + previous.1, q * current.2 + previous.2)
    let det := next.1 * current.2 - current.1 * next.2
    change (if denominator = 0 then some ([], current) else
      if det = 1 ∨ det = -1 then do
        let i ← projectiveIndex (det * next.2) current.2
        let (tail, last) ← convergentPath fuel denominator (numerator % denominator) current next
        pure ((i, 1) :: tail, last)
      else none) = some (row, endpoint) at hPath
    rw [ite_eq_right hDen] at hPath
    by_cases hDet : det = 1 ∨ det = -1
    · rw [ite_eq_left hDet] at hPath
      cases hIndex : projectiveIndex (det * next.2) current.2 with
      | none => simp [hIndex] at hPath
      | some i =>
        cases hTail : convergentPath fuel denominator (numerator % denominator) current next with
        | none => simp [hIndex, hTail] at hPath
        | some tailPair =>
          rcases tailPair with ⟨tail, last⟩
          have hPair : (i, 1) :: tail = row ∧ last = endpoint := by
            simpa [hIndex, hTail] using hPath
          rcases hPair with ⟨rfl, rfl⟩
          have hStep : period i = potential next - potential current :=
            hEdge current next hDet i hIndex
          have hRest := ih hTail
          change (↑(1 : ℤ) : R) * period i + evaluate period tail = _
          rw [Int.cast_one, one_mul, hStep, hRest]
          abel
    · simp [hDet] at hPath

/-- The computed path evaluates to the difference of the two endpoint
potentials. The algorithm checks the final homogeneous coordinates. -/
theorem evaluate_fromInfinity {R : Type*} [Ring R] {potential : ℤ × ℤ → R} {period : ℕ → R}
    (hCusp : ∀ a b, SameCusp a b → potential a = potential b)
    (hEdge : EdgePeriods potential period) {point : ℤ × ℤ} {row : Row}
    (hPath : fromInfinity point = some row) :
    evaluate period row = potential point - potential (1, 0) := by
  cases hRun : convergentPath 24 point.1 point.2 (0, 1) (1, 0) with
  | none => simp [fromInfinity, hRun] at hPath
  | some result =>
    rcases result with ⟨computed, endpoint⟩
    unfold fromInfinity at hPath
    rw [hRun] at hPath
    change (if SameCusp endpoint point then some computed else none) = some row at hPath
    by_cases hSame : SameCusp endpoint point
    · rw [ite_eq_left hSame] at hPath
      have hRow := Option.some.inj hPath
      rw [← hRow, evaluate_convergentPath hEdge hRun, hCusp endpoint point hSame]
    · simp [hSame] at hPath

def bottomRow (i : ℕ) : ℤ × ℤ := if i = 389 then (0, 1) else (1, i)

def maninRow (i : ℕ) (threeTerms : Bool) : Option Row := do
  let (c, d) := bottomRow i
  if threeTerms then
    let j ← projectiveIndex d (-c - d)
    let k ← projectiveIndex (-c - d) c
    pure [(i, 1), (j, 1), (k, 1)]
  else
    let j ← projectiveIndex d (-c)
    pure [(i, 1), (j, 1)]

def heckeRow (i : ℕ) : Option Row := do
  let (a, c) : ℤ × ℤ := if i = 389 then (0, 1) else (-1, i)
  let (b, d) : ℤ × ℤ := if i = 389 then (1, 0) else (0, 1)
  let diagonal ← path (2 * a, c) (2 * b, d)
  let even ← path (a, 2 * c) (b, 2 * d)
  let odd ← path (a + c, 2 * c) (b + d, 2 * d)
  pure ((i, 2) :: (diagonal ++ even ++ odd))

/-- Alternating the two Manin relations gives rows 0 through 779. The next
390 rows encode `T₂ + 2`. Invalid row indices have no value. -/
def periodRelation (i : ℕ) : Option Row :=
  if i < 780 then maninRow (i / 2) (decide (i % 2 = 1))
  else if i < 1170 then heckeRow (i - 780)
  else none

-- The rational witness from check_389a1_central_vanishing.py, scaled by 290.
def windingWitness : Row :=
  [(0, 1372), (1, -1082), (2, 1082), (3, 19), (4, 64), (5, -172), (6, 223),
   (7, 141), (8, -76), (9, 98), (10, -170), (11, 4), (12, -243), (13, 31),
   (14, 20), (15, 90), (16, -101), (17, 435), (18, -424), (19, -89), (20, 91),
   (21, -157), (22, 110), (23, 100), (24, 233), (25, -119), (26, -143), (27, 143),
   (28, -266), (29, -90), (30, 310), (31, -174), (32, 64), (33, 170), (34, -256),
   (35, 22), (36, 156), (37, -178), (38, 5), (39, 24), (40, 146), (41, 74),
   (42, -193), (43, 132), (44, -296), (45, -44), (46, 305), (47, 129), (48, -390),
   (49, 152), (50, 58), (51, -274), (52, 274), (53, 30), (54, -30), (55, 420),
   (56, -7), (57, 143), (58, -153), (59, 153), (60, -221), (61, -219), (62, 221),
   (63, -11), (64, -159), (65, 19), (66, -74), (67, 100), (68, 17), (69, 37),
   (70, -135), (71, 253), (72, -242), (76, 75), (77, -75), (78, 75), (79, 45),
   (80, -155), (81, 101), (82, -68), (83, -33), (84, 125), (85, -83), (86, 83),
   (87, 324), (88, -154), (89, 335), (90, -335), (91, 335), (92, -552), (93, 332),
   (94, -332), (95, 140), (96, -21), (97, 205), (98, -205), (99, 418), (100, -310),
   (101, 251), (102, -224), (103, -196), (104, 44), (110, -253), (111, 253), (112, -321),
   (113, 266), (114, -266), (115, -204), (116, 204), (117, 31), (118, -4), (119, 24),
   (120, 196), (124, -251), (125, 251), (126, -251), (127, 179), (128, -109), (129, -3),
   (130, 223), (131, -117), (132, 7), (133, 103), (134, 7), (135, 213), (136, -251),
   (142, -418), (146, -30), (147, 30), (148, -30), (149, 9), (150, -9), (151, 235),
   (152, -235), (153, 109), (154, -109), (155, -63), (156, 3), (160, -152), (164, -19),
   (165, 19), (166, -19), (167, 6), (168, -27), (169, 121), (170, -121), (171, 11),
   (172, -109), (176, -294), (177, 184), (178, -276), (179, 266), (180, -266), (181, 266),
   (182, -266), (183, 325), (184, -215), (188, -184), (189, 184), (190, -6), (191, 6),
   (192, -98), (196, -253), (202, -37), (203, 37), (204, 173), (205, -173), (206, 173),
   (207, -117), (208, -100), (209, 100), (210, -100), (214, 157), (218, -90), (219, 90),
   (220, -90), (224, -31), (225, 31), (226, -31), (230, 102), (234, -266), (238, -184),
   (244, -335), (245, 378), (246, -143), (247, 143), (248, -143), (256, -205), (257, 205),
   (258, -205), (259, 194), (260, -247), (261, -117), (262, 117), (263, -117), (264, 62),
   (265, 48), (266, -48), (267, 121), (268, -121), (269, 121), (270, -121), (271, 11),
   (272, -9), (273, -11), (274, 11), (278, 219), (288, -213), (289, 35), (290, -35),
   (291, 35), (292, -35), (293, 35), (294, -35), (295, 121), (296, -11), (297, 11),
   (298, -11), (299, 11), (300, -124), (301, 124), (302, -124), (303, 187), (304, -124),
   (308, 75), (309, -75), (310, 75), (311, -117), (312, 64), (313, 19), (314, -19),
   (320, 119), (321, -119), (322, 119), (328, -100), (334, -19), (335, -36), (336, -11),
   (337, 11), (338, -11), (342, -121), (346, 75), (352, -24), (353, 24), (354, -24),
   (360, -31), (361, 31), (362, -90), (368, -19), (380, -24), (386, 117), (390, -19),
   (394, -16), (395, 102), (396, -324), (400, -79), (401, 20), (402, 158), (403, -158),
   (404, -27), (405, 27), (406, 101), (407, -101), (408, -9), (412, -101), (413, 101),
   (414, -35), (420, -90), (421, 90), (422, -20), (430, 89), (434, -325), (438, -378),
   (446, 133), (447, -183), (448, 173), (452, -45), (453, 45), (454, -153), (460, -143),
   (461, 143), (462, 73), (472, -187), (492, -4), (493, 4), (494, -4), (495, 4),
   (496, -4), (497, -101), (498, 101), (502, -143), (524, 174), (525, -174), (526, 174),
   (527, -174), (528, 119), (536, -11), (537, 11), (538, -11), (542, -121), (546, -48),
   (547, 48), (548, 11), (550, -90), (556, -35), (562, -101), (566, -45), (578, 117),
   (579, -117), (580, 117), (584, 117), (592, -11), (604, -6), (616, 101), (620, -4),
   (634, 174), (638, 174), (639, -174), (640, 174), (656, 147), (780, -58), (782, 54),
   (783, -182), (784, -11), (785, 83), (786, 106), (787, -55), (788, -167), (789, 178),
   (790, 33), (791, -105), (792, -57), (794, 178), (795, -68), (796, -117), (797, 117),
   (798, 11), (800, -110), (801, 29), (802, 170), (803, -217), (804, 119), (805, 108),
   (806, -152), (807, -110), (808, -68), (810, 220), (812, 70), (813, -13), (814, -27),
   (815, -59), (819, -60), (820, 27), (821, 110), (822, -21), (823, -98), (824, -59),
   (826, 110), (827, 151), (828, -92), (829, -112), (831, 210), (837, 235), (839, -10),
   (843, 2), (845, -53), (846, -55), (854, 110), (855, -113), (856, 63), (857, 86),
   (864, -47), (865, 110), (883, 27), (912, -55), (913, -42), (915, 110), (916, -11)]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem winding_certificate :
    (checkedSum periodRelation windingWitness).map normalize = some [(389, 290)] := by
  decide +kernel

/-- Any characteristic-zero period pairing annihilating the Manin and Hecke
relations above vanishes on the winding symbol `{0, ∞}`. -/
theorem winding_period_eq_zero {R : Type*} [Ring R] [NoZeroDivisors R] [CharZero R]
    (period : ℕ → R)
    (hRel : ∀ i row, periodRelation i = some row → evaluate period row = 0) :
    period 389 = 0 := by
  cases hSum : checkedSum periodRelation windingWitness with
  | none =>
    have h := winding_certificate
    simp [hSum] at h
  | some total =>
    have hNormal : normalize total = [(389, 290)] := by simpa [hSum] using winding_certificate
    have hZero := evaluate_checkedSum_eq_zero period hSum hRel
    rw [← evaluate_normalize period, hNormal] at hZero
    have hProduct : (↑(290 : ℤ) : R) * period 389 = 0 := by simpa [evaluate] using hZero
    exact (mul_eq_zero.mp hProduct).resolve_left (Int.cast_ne_zero.mpr (by decide))

#print axioms winding_certificate
#print axioms winding_period_eq_zero
#print axioms evaluate_fromInfinity

end BSD.Curve389A1
