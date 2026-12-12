# Keeping the level in the semistable modularity proof

The curve needs a normalized form at **level 11**. A theorem that returns a
form at some unspecified level cannot by itself supply that information.

## What the proof retains

In the pinned [semistable proof](https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/P2M/Sol/S_WeierstrassCurve_modularity_of_semistableModel.lean),
both branches end by applying `isModular_map_of_mlc1`. The argument to that
function still carries the [exact conductor](https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Definitions/Def_WeierstrassCurve_Mlc1RowStatement.lean).
The [extractor](extract_exact_level.py) returns the argument in each branch.

| Branch | Which level is relevant? |
| --- | --- |
| Irreducible at 3 | The output of the lift at 3 for the original curve |
| Switch to another curve | The output of the final lift at 5 for the original curve |

In the second branch, the intermediate level belongs to the auxiliary
curve. Its squarefreeness supplies divisibility bounds for the lift at 5.
Treating it as the conductor of the original curve would be unjustified.

## Why 11a1 can start at three

The [three-division polynomial](ElevenA1ThreeDivision.lean) is

$$
3x^4 - 4x^3 - 60x^2 - 237x - 21.
$$

Write a hypothetical rational root as a reduced fraction `a/b`. Multiply by
`b⁴` before reducing modulo two. This keeps even denominators in the test.

| Parity of a | Parity of b | Value of a⁴ + ab³ + b⁴ modulo two |
| --- | --- | --- |
| Even | Odd | 1 |
| Odd | Even | 1 |
| Odd | Odd | 1 |
| Even | Even | 0, excluded by coprimality |

Lean proves that there is no rational root. The upstream
[irreducibility criterion](https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Theorems/Thm_WeierstrassCurve_galoisRepIsIrreducible_three_of_forall_eval_Psi3_ne_zero.lean)
asks for this fact and a nonzero discriminant. The local test
`rankViaThree` combines those two verified facts with semistability.
It retains three hypotheses covering irreducibility, residual modularity
with inertia control, and lifting at three.

[The direct route](three_route.py) generates an upstream proof candidate
using those three theorems. With `--count` it follows plain import lines in
the pinned Git tree. The original solution module reaches 57,044 local
modules including itself. The union from the three direct imports contains
56,877. The generated wrapper is excluded from the second count. These
counts describe source dependencies only. The direct route still needs
the upstream toolchain, Mathlib revision and a full check of its dependencies.

The generated file ends with `elevenModelModular`, targeting the explicit
integral model at level 11. The `--interface` option, after running
`extract_exact_level.py`, isolates the specialization as
`levelElevenFromLift`. This specialization passed the local kernel check
with the three-route lifting result as a hypothesis. The upstream imports
and the final application in `elevenModelModular` remain unverified.

## A shared input for two curves

The [projective root test](BSDThreeReduction.lean) works at any prime.
After clearing denominators, a rational root would give a pair of residues
that solves the homogeneous polynomial. A reduced fraction cannot give
the pair (0, 0). For both 11a1 and 389a1, the only solution modulo two
is (0, 0).

The local adapter `threeLiftFromExport` converts the upstream statement to
the explicit hypothesis `ThreeLift`. The theorem `rank_and_central_of_three`
then gives rank equality for 11a1 and central vanishing for a weight-two
form at level 389. Both conclusions remain conditional on the lift. The
second conclusion extends to the [actual curve on the right half-plane](SPLIT-CENTRAL.md). Its exact order of vanishing remains open.

## What has to be verified

The script reads three files at the pinned Git revision and generates two
local files. It never changes the external checkout.

* `ExactLevelExport.lean` contains the modified proof in its upstream
  environment. The generated source still needs a full upstream build and
  an axiom audit of `exactLevelOfSemistable`.
* `ExactLevelInterface.lean` tests the [external definitions](https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Definitions/Def_FLTPrelim_Modularity.lean)
  in the local Lean version. It omits the upstream finite instance and
  reuses the point-count expressions. The branch test parameterizes
  irreducibility, residual modularity, inertia and congruence. It takes six
  results as hypotheses. The adapter `fromMlc1` converts the exact witness
  without assuming coefficient equalities beyond those supplied by that
  witness. The conditional theorem `rankFromExport` applies semistability
  and the [curve reduction](ElevenA1ArithmeticInput.lean).

The export targets Lean 4.33.1. The interface test uses Lean 4.37.0-rc1.
A checked theorem in a single compatible environment is still needed to
remove the modularity hypothesis. Neither a source transformation nor a
successful test of the interface supplies that theorem.

## Reproduce the interface checks

After building this project, set FLT to a local checkout of the linked repository containing the pinned revision. Run these commands at the project root.

```sh
python extract_exact_level.py "$FLT"
python three_route.py "$FLT" --interface --count
lake env lean .lake/audit/ExactLevelInterface.lean
lake env lean .lake/audit/LevelElevenInterface.lean
```

The two other generated files, `ExactLevelExport.lean` and `ExactLevelViaThree.lean`, target the external project. They are outside the default build. The generated adaptations of its sources retain the upstream Apache-2.0 attribution.
