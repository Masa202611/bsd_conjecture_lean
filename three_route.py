"""Produce a standalone upstream lemma and count repository-local imports."""
import argparse
from pathlib import Path
import subprocess

rev = "6e837e75355538c7f80bab5b956861e86c4eacc2"
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("source", type=Path, help="Local FLT checkout containing the pinned commit")
parser.add_argument("--interface", action="store_true")
parser.add_argument("--count", action="store_true")
args = parser.parse_args()
repo = args.source.resolve(strict=True)
dest = Path(__file__).resolve().parent / ".lake" / "audit"
dest.mkdir(parents=True, exist_ok=True)
test = "galoisRepIsIrreducible_three_of_forall_eval_Psi3_ne_zero"
res = "isResiduallyModular_three_and_noInertiaFixedTorsion_and_not_cube_dvd_of_isSemistableModel"
lift = "modularityLiftingAtConductor_threeFive_of_level_of_inertia_moves_torsion_of_eq_three_of_not_cube_dvd"
imports = ["Theorems.Thm_WeierstrassCurve_" + name for name in (test, res, lift)]
source = "".join("import " + name + "\n" for name in imports) + f"""
open WeierstrassCurve

theorem exactLevelViaThree (W : WeierstrassCurve ℤ) (hd : W.Δ ≠ 0)
    (hs : W.IsSemistableModel)
    (hdq : (W.map (Int.castRingHom ℚ)).Δ ≠ 0)
    (hn : ∀ x : ℚ, (W.map (Int.castRingHom ℚ)).Ψ₃.eval x ≠ 0) :
    Mlc1IsModularModelOfExactConductorLevel W := by
  have hi : W.ModRepIsIrreducible 3 := {test} _ hdq hn
  obtain ⟨M, hp, hr, hc, ht⟩ := {res} W hd hs hi
  haveI : NeZero M := ⟨hp.ne'⟩
  exact {lift} 3 rfl W hd hs hi M hr ht hc

#print axioms exactLevelViaThree
"""
def section(file, start, stop):
    data = Path(__file__).with_name(file + ".lean").read_text(encoding="utf-8")
    i = data.index(start)
    return data[i:data.index(stop, i)]


curve = "\nnamespace BSD.ElevenA1\nopen Polynomial\n\n" + "".join([
    section("ElevenA1Local", "def model", "theorem discriminant_mod"),
    section("ElevenA1ThreeDivision", "theorem psi_three_eval", "#print axioms"),
    section("ElevenA1ArithmeticInput", "theorem semistable_input", "theorem reduction_trace"),
    section("ElevenA1ConductorWitness", "theorem exactConductorLevel_eq_eleven", "#print axioms"),
])
curve += """
theorem levelElevenFromLift
    (liftAtThree : ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → W.IsSemistableModel →
      (W.map (Int.castRingHom ℚ)).Δ ≠ 0 →
      (∀ x : ℚ, (W.map (Int.castRingHom ℚ)).Ψ₃.eval x ≠ 0) →
      Mlc1IsModularModelOfExactConductorLevel W) :
    (model ℤ).IsModularModelOfLevel 11 := by
  obtain ⟨N, _, hs, supp, form⟩ := liftAtThree (model ℤ)
    semistable_input.1 semistable_input.2 three_input.1 three_input.2
  have he := exactConductorLevel_eq_eleven hs supp
  subst N
  exact form

#print axioms levelElevenFromLift
end BSD.ElevenA1
"""
conclusion = """
theorem elevenModelModular :
    (BSD.ElevenA1.model ℤ).IsModularModelOfLevel 11 :=
  BSD.ElevenA1.levelElevenFromLift exactLevelViaThree

#print axioms elevenModelModular
"""
(dest / "ExactLevelViaThree.lean").write_text(source + curve + conclusion, encoding="utf-8")

if args.interface:
    # Reuse the pinned definitions extracted by extract_exact_level.py.
    raw = (dest / "ExactLevelInterface.lean").read_text(encoding="utf-8")
    defs = raw[raw.index("set_option autoImplicit"):raw.index('local notation "Curve"')]
    defs = defs[:defs.rindex("namespace WeierstrassCurve")]
    head = ("module\nimport BSDCuspCharts\n"
            "import Mathlib.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Basic\n"
            "import Mathlib.Data.Nat.Squarefree\nimport Mathlib.Tactic.FieldSimp\n"
            "import Mathlib.Tactic.NormNum\nimport Mathlib.Tactic.Ring\n")
    isolated = head + defs + "\nopen WeierstrassCurve\n" + curve.replace(
        "BSD.ElevenA1", "Audit.ElevenA1")
    (dest / "LevelElevenInterface.lean").write_text(isolated, encoding="utf-8")

if args.count:
    files = subprocess.check_output(
        ["git", "ls-tree", "-r", "--name-only", "-z", rev], cwd=repo
    ).decode("utf-8").split("\0")
    graph = {path[:-5].replace("/", "."): set() for path in files if path.endswith(".lean")}
    lines = subprocess.check_output(
        ["git", "-c", "core.quotePath=false", "grep", "-e", "^import ", rev, "--", "*.lean"], cwd=repo
    )
    for line in lines.decode("utf-8").splitlines():
        path, sep, dep = line.partition(".lean:import ")
        if sep and dep.split():
            graph.setdefault(path.split(":", 1)[1].replace("/", "."), set()).add(dep.split()[0])

    def closure(roots):
        seen = set()
        todo = list(roots)
        while todo:
            x = todo.pop()
            if x in graph and x not in seen:
                seen.add(x)
                todo.extend(graph[x])
        return seen

    full = closure(["P2M.Sol.S_WeierstrassCurve_modularity_of_semistableModel"])
    direct = closure(imports)
    assert set(imports) <= direct and full
    print("original", len(full), "direct", len(direct),
          "removed", len(full - direct), "added", len(direct - full))
