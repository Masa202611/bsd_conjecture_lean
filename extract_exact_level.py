"""Export an exact-level variant and a separate local interface test.
Use only with the reviewed anthropics/fermats-last-theorem revision.
Generated source stays in the local audit cache. No upstream files are edited.
"""
import argparse
from pathlib import Path
import subprocess

revision = "6e837e75355538c7f80bab5b956861e86c4eacc2"
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("source", type=Path, help="Local FLT checkout containing the pinned commit")
args = parser.parse_args()
repo = args.source.resolve(strict=True)
dest = Path(__file__).resolve().parent / ".lake" / "audit"
dest.mkdir(exist_ok=True, parents=True)


def read(path):
    return subprocess.check_output(
        ["git", "show", revision + ":" + path + ".lean"], cwd=repo
    ).decode("utf-8")


def cut(source, start, end):
    i = source.index(start)
    return source[i:source.index(end, i)]


notice = "-- Adapted from anthropics/fermats-last-theorem, Apache-2.0, " + revision + "\n"
src = read("P2M/Sol/S_WeierstrassCurve_modularity_of_semistableModel")
start = "theorem modularity_of_semistableModel'"
proof = cut(src, start, "\nend WeierstrassCurve")
discard = "exact isModular_map_of_mlc1\n      "
assert proof.count(discard) == 2
proof = proof.replace(start, "theorem exactLevelOfSemistable").replace(
    "(W.map (Int.castRingHom ℚ)).IsModular := by",
    "Mlc1IsModularModelOfExactConductorLevel W := by"
).replace(discard, "exact ")
assert "IsModular := by" not in proof
(dest / "ExactLevelExport.lean").write_text(
    notice + src[:src.index(start)] + proof +
    "\n#print axioms exactLevelOfSemistable\nend WeierstrassCurve\nend\n",
    encoding="utf-8")

defs = read("Definitions/Def_FLTPrelim_Modularity")
row = read("Definitions/Def_WeierstrassCurve_Mlc1RowStatement")
interface = (cut(defs, "set_option autoImplicit", "namespace Affine") +
             cut(defs, "section Card", "def IsModularModel (") +
             "end WeierstrassCurve\nend\n\n" +
             cut(row, "def Mlc1IsModularModelOfExact", "def Mlc1ModularityLifting"))
# Recheck both branches with the six deep inputs as explicit
# arguments. The representation predicates are opaque parameters here.
branches = """
namespace WeierstrassCurve
local notation "Curve" => WeierstrassCurve ℤ
local notation "Exact" => Mlc1IsModularModelOfExactConductorLevel
def CubeFreeAway (p M : ℕ) : Prop := ∀ q : ℕ, q.Prime → q ≠ p → ¬ q ^ 3 ∣ M

theorem checkedBranches
    (ModRepIsIrreducible : Curve → ℕ → Prop)
    (IsResiduallyModularOfLevel : Curve → ℕ → ℕ → Prop)
    (moves : Curve → ℕ → Prop) (congruent : Curve → Curve → Prop)
    (modThreeOrFiveIrreducible : ∀ W : Curve, W.Δ ≠ 0 → W.IsSemistableModel →
      W.ModRepIsIrreducible 3 ∨ W.ModRepIsIrreducible 5)
    (threeFiveSwitchCurve : ∀ W : Curve, W.Δ ≠ 0 → W.IsSemistableModel →
      W.ModRepIsIrreducible 5 → ∃ V : Curve, V.Δ ≠ 0 ∧ V.IsSemistableModel ∧
        V.ModRepIsIrreducible 3 ∧ congruent V W)
    (isResiduallyModular_three_and_noInertiaFixedTorsion_and_not_cube_dvd_of_isSemistableModel :
      ∀ W : Curve, W.Δ ≠ 0 → W.IsSemistableModel → W.ModRepIsIrreducible 3 →
      ∃ M : ℕ, 0 < M ∧ W.IsResiduallyModularOfLevel 3 M ∧ CubeFreeAway 3 M ∧ moves W M)
    (liftingAtConductor_three_of_level_hns : ∀ p : ℕ, p = 3 → ∀ W : Curve,
      W.Δ ≠ 0 → W.IsSemistableModel → W.ModRepIsIrreducible p → ∀ M : ℕ, [NeZero M] →
      W.IsResiduallyModularOfLevel p M → moves W M → CubeFreeAway p M → Exact W)
    (isResiduallyModularOfLevel_of_switch : ∀ {V W : Curve} {N : ℕ},
      V.IsModularModelOfLevel N → (∀ q : ℕ, q.Prime → (q : ℤ) ∣ V.Δ → q ∣ N) →
      congruent V W → W.IsResiduallyModularOfLevel 5 N)
    (liftingAtConductor_threeFive_of_level_not_sq_dvd : ∀ p : ℕ, p = 3 ∨ p = 5 →
      ∀ W : Curve, W.Δ ≠ 0 → W.IsSemistableModel → W.ModRepIsIrreducible p →
      ∀ M : ℕ, [NeZero M] → W.IsResiduallyModularOfLevel p M → ¬ p ^ 2 ∣ M →
      CubeFreeAway p M → Exact W)
    """ + proof.split("theorem exactLevelOfSemistable ")[1] + """
#print axioms checkedBranches
end WeierstrassCurve
"""
branches = branches.replace("haveI : NeZero", "have : NeZero")
for pred in ("ModRepIsIrreducible", "IsResiduallyModularOfLevel"):
    for obj in ("V", "W"):
        branches = branches.replace(obj + "." + pred, pred + " " + obj)
adapter = """
namespace BSD

theorem fromMlc1 {W : WeierstrassCurve ℤ}
    (h : Mlc1IsModularModelOfExactConductorLevel W) : ExactLevelData W := by
  obtain ⟨N, _, hs, hp, f, hnorm, ht⟩ := h
  exact ⟨N, hs, hp, f, hnorm.qCoeff_one, hnorm.qCoeff_mul_of_coprime,
    hnorm.qCoeff_prime_pow_of_not_dvd, hnorm.qCoeff_prime_pow_of_dvd, ht⟩

open ElevenA1

theorem rankFromExport (lift : ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 →
    W.IsSemistableModel → Mlc1IsModularModelOfExactConductorLevel W) :
    ∃ A : ℂ → ℂ, Differentiable ℂ A ∧
      (∀ s : ℂ, 2 < s.re → A s = (model ℚ).LSeries s) ∧
      analyticOrderAt A 1 = (Module.finrank ℤ RationalPoints : ℕ∞) :=
  rank_eq_of_exact_level (fromMlc1 (lift _ semistable_input.1 semistable_input.2))

#print axioms fromMlc1
#print axioms rankFromExport

/-- Three external inputs, with the representation predicates left abstract. -/
theorem rankViaThree
    (irr : WeierstrassCurve ℤ → Prop)
    (res moves : WeierstrassCurve ℤ → ℕ → Prop)
    (test : ∀ W : WeierstrassCurve ℤ, (W.map (Int.castRingHom ℚ)).Δ ≠ 0 →
      (∀ x : ℚ, (W.map (Int.castRingHom ℚ)).Ψ₃.eval x ≠ 0) → irr W)
    (residual : ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → W.IsSemistableModel → irr W →
      ∃ M : ℕ, 0 < M ∧ res W M ∧ WeierstrassCurve.CubeFreeAway 3 M ∧ moves W M)
    (lift : ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → W.IsSemistableModel → irr W →
      ∀ M : ℕ, [NeZero M] → res W M → moves W M → WeierstrassCurve.CubeFreeAway 3 M →
        Mlc1IsModularModelOfExactConductorLevel W) :
    ∃ A : ℂ → ℂ, Differentiable ℂ A ∧
      (∀ s : ℂ, 2 < s.re → A s = (model ℚ).LSeries s) ∧
      analyticOrderAt A 1 = (Module.finrank ℤ RationalPoints : ℕ∞) := by
  have hi := test (model ℤ) three_input.1 three_input.2
  obtain ⟨M,hp,hr,hc,ht⟩ := residual _ semistable_input.1 semistable_input.2 hi
  have : NeZero M := ⟨hp.ne'⟩
  exact rank_eq_of_exact_level (fromMlc1
    (lift _ semistable_input.1 semistable_input.2 hi M hr ht hc))

#print axioms rankViaThree

theorem threeLiftFromExport
    (upstream : ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → W.IsSemistableModel →
      (W.map (Int.castRingHom ℚ)).Δ ≠ 0 →
      (∀ x : ℚ, (W.map (Int.castRingHom ℚ)).Ψ₃.eval x ≠ 0) →
      Mlc1IsModularModelOfExactConductorLevel W) : ThreeLift :=
  fun W hd hs hq hn => fromMlc1 (upstream W hd hs hq hn)

#print axioms threeLiftFromExport
end BSD
"""
(dest / "ExactLevelInterface.lean").write_text(
    notice + "module\nimport BSDThreeReduction\n"
    + interface + branches + adapter, encoding="utf-8")
