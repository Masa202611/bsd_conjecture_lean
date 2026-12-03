module

public import ElevenA1UnitGroup
import Mathlib.LinearAlgebra.Dimension.Torsion.Basic
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.NumberTheory.Height.EllipticCurve
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.Tactic.NormNum

/-!
# Algebraic rank zero for 11a1

Surjectivity of doubling supplies the finite quotient used in height descent.
A finitely generated free abelian group on which doubling is surjective has no basis vectors.
-/

@[expose] public section

namespace BSD.ElevenA1

open WeierstrassCurve.Affine

local instance : (model ℚ).toAffine.IsElliptic :=
  ⟨isUnit_iff_ne_zero.mpr (by
    change (model ℚ).Δ ≠ 0
    rw [← map_model (Int.castRingHom ℚ), WeierstrassCurve.map_Δ, discriminant]
    norm_num)⟩

theorem rationalPoints_fg : AddGroup.FG RationalPoints := by
  have hr : (nsmulAddMonoidHom (α := RationalPoints) 2).range = ⊤ := by
    apply AddMonoidHom.range_eq_top.mpr
    intro P
    obtain ⟨Q, hQ⟩ := exists_rational_double P
    exact ⟨Q, by simpa [two_nsmul] using hQ⟩
  have hidx : (nsmulAddMonoidHom (α := RationalPoints) 2).range.FiniteIndex := by
    rw [hr]
    infer_instance
  obtain ⟨C, hC⟩ := approx_parallelogram_law (model ℚ).toAffine
  refine AddCommGroup.fg_of_descent' hidx (fun P => ?_) hC
  rw [Point.naiveHeight_eq_logHeight]
  exact Height.logHeight_nonneg _

/-- The Mordell–Weil rank of the rational points on the model 11a1 is zero. -/
theorem rationalPoints_finrank_eq_zero : Module.finrank ℤ RationalPoints = 0 := by
  classical
  let : Module.Finite ℤ RationalPoints := Module.Finite.iff_addGroup_fg.mpr rationalPoints_fg
  let T := Submodule.torsion ℤ RationalPoints
  let A := RationalPoints ⧸ T
  let b := Module.Free.chooseBasis ℤ A
  have noBasisVector (i : Module.Free.ChooseBasisIndex ℤ A) : False := by
    obtain ⟨P, hP⟩ := T.mkQ_surjective (b i)
    obtain ⟨Q, hQ⟩ := exists_rational_double P
    have he : T.mkQ Q + T.mkQ Q = b i := by rw [← map_add, hQ, hP]
    have hc := congrArg (fun z => b.repr z i) he
    simp only [map_add, Finsupp.add_apply, Module.Basis.repr_self, Finsupp.single_eq_same] at hc
    omega
  let : Subsingleton A := ⟨fun a a' => b.repr.injective (Finsupp.ext fun i => (noBasisVector i).elim)⟩
  have hz : Module.finrank ℤ A = 0 := Module.finrank_zero_of_subsingleton
  exact (finrank_quotient_eq_of_le_torsion (M' := T) le_rfl).symm.trans hz

#print axioms rationalPoints_fg
#print axioms rationalPoints_finrank_eq_zero

end BSD.ElevenA1
