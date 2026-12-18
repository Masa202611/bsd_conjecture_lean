module

public import BSDTail5000
public import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! One geometric bound gives both continuity on the closed interval
and termwise differentiation on its interior. -/

@[expose] public section
namespace BSD
open Set

noncomputable def remainder5000 (a : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑' j : ℕ, a j * x^(5000+j)

theorem uniform_tail5000 (a : ℕ → ℝ) (h : ∀ j, |a j| ≤ ((j : ℝ)+5001)^2) :
    ContinuousOn (remainder5000 a) (Icc 0 (992/1000)) ∧
    (∀ x ∈ Icc (0 : ℝ) (992/1000),
      HasSum (fun j : ℕ => a j * x^(5000+j)) (remainder5000 a x)) ∧
    ∀ x ∈ Ioo (0 : ℝ) (992/1000), DifferentiableAt ℝ (remainder5000 a) x ∧ HasSum
      (fun j : ℕ => ((j : ℝ)+5000) * a j * x^(4999+j)) (deriv (remainder5000 a) x) := by
  let u := fun j : ℕ => (7/1000000 : ℝ) * (993/1000)^j
  let g := fun (j : ℕ) (x : ℝ) => a j * x^(5000+j)
  let d := fun (j : ℕ) (x : ℝ) => ((j : ℝ)+5000) * a j * x^(4999+j)
  have hu : Summable u := (summable_geometric_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 993/1000) (by norm_num)).mul_left _
  have hb (j : ℕ) (x : ℝ) (hx : x ∈ Icc (0 : ℝ) (992/1000)) : ‖g j x‖ ≤ u j := by
    rw [Real.norm_eq_abs]
    exact (tail5000_term hx.1 hx.2 j (h j)).1.trans (tail5000_majorant j)
  have hd (j : ℕ) (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) (992/1000)) : ‖d j x‖ ≤ u j := by
    rw [Real.norm_eq_abs]
    exact (tail5000_term hx.1.le hx.2.le j (h j)).2.trans (tail5000_majorant j)
  have hg (j : ℕ) (y : ℝ) : HasDerivAt (g j) (d j y) y := by
    have he : d j y = a j * ((↑(5000+j : ℕ) : ℝ) * y^(5000+j-1)) := by
      unfold d
      rw [show 5000+j-1 = 4999+j by omega]
      push_cast
      ring
    rw [he]
    exact (hasDerivAt_pow (5000+j) y).const_mul _
  have hs (x : ℝ) (hx : x ∈ Icc (0 : ℝ) (992/1000)) : Summable (fun j => g j x) :=
    .of_norm_bounded hu fun j => hb j x hx
  refine ⟨continuousOn_tsum (fun j => (continuous_iff_continuousAt.mpr fun y => (hg j y).continuousAt).continuousOn)
    hu hb, fun x hx => (hs x hx).hasSum, ?_⟩
  intro x hx
  have hder : HasDerivAt (remainder5000 a) (∑' j, d j x) x :=
    hasDerivAt_tsum_of_isPreconnected (g := g) (g' := d) hu isOpen_Ioo
      isPreconnected_Ioo (fun j y _ => hg j y) hd hx (hs x ⟨hx.1.le, hx.2.le⟩) hx
  refine ⟨hder.differentiableAt, ?_⟩
  rw [hder.deriv]
  exact (show Summable (fun j => d j x) from
    .of_norm_bounded hu fun j => hd j x hx).hasSum

#print axioms uniform_tail5000
end BSD
