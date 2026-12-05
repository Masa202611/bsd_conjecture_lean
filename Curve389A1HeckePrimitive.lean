module

public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Complex.Convex
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-! A primitive of a weight-two `T₂` eigenfunction of eigenvalue `-2` has
a constant Hecke combination. Taking cusp limits transfers this equation to
periods represented by differences of endpoint potentials. -/

@[expose] public section

namespace BSD.Curve389A1

open Complex Filter Set UpperHalfPlane
open scoped Topology

noncomputable def heckePrimitive (P : ℂ → ℂ) (z : ℂ) : ℂ :=
  2 * P z + (P (2 * z) + (P (z / 2) + P ((z + 1) / 2)))

/-- The weight-two Hecke equation for `f` makes the corresponding linear
combination of its primitives constant throughout the upper half plane. -/
theorem heckePrimitive_eqOn_const {f P : ℂ → ℂ}
    (hPrimitive : ∀ z ∈ upperHalfPlaneSet, HasDerivAt P (f z) z)
    (hEigen : ∀ z ∈ upperHalfPlaneSet,
      2 * f z + (2 * f (2 * z) + (f (z / 2) / 2 + f ((z + 1) / 2) / 2)) = 0) :
    EqOn (heckePrimitive P) (fun _ => heckePrimitive P Complex.I) upperHalfPlaneSet := by
  have hDeriv : ∀ z ∈ upperHalfPlaneSet, HasDerivAt (heckePrimitive P) 0 z := by
    intro z hz
    have hz' : 0 < z.im := hz
    have hDbl : 2 * z ∈ upperHalfPlaneSet := by
      change 0 < (2 * z).im
      simpa [mul_im] using mul_pos (show (0 : ℝ) < 2 by norm_num) hz'
    have hHalf : z / 2 ∈ upperHalfPlaneSet := by
      change 0 < (z / 2).im
      simpa only [div_ofNat_im, Nat.cast_ofNat] using div_pos hz' (show (0 : ℝ) < 2 by norm_num)
    have hShift : (z + 1) / 2 ∈ upperHalfPlaneSet := by
      change 0 < ((z + 1) / 2).im
      simpa only [div_ofNat_im, Nat.cast_ofNat, add_im, one_im, add_zero] using
        div_pos hz' (show (0 : ℝ) < 2 by norm_num)
    have hd := (hPrimitive (2 * z) hDbl).comp z ((hasDerivAt_id z).const_mul (2 : ℂ))
    have hh := (hPrimitive (z / 2) hHalf).comp z ((hasDerivAt_id z).div_const (2 : ℂ))
    have hs := (hPrimitive ((z + 1) / 2) hShift).comp z
      (((hasDerivAt_id z).add_const (1 : ℂ)).div_const (2 : ℂ))
    have hSum := ((hPrimitive z hz).const_mul (2 : ℂ)).add (hd.add (hh.add hs))
    have hSlope : 2 * f z + (f (2 * z) * (2 * 1) +
        (f (z / 2) * (1 / 2) + f ((z + 1) / 2) * (1 / 2))) = 0 := by
      linear_combination hEigen z hz
    rw [← hSlope]
    exact hSum
  apply isOpen_upperHalfPlaneSet.eqOn_of_deriv_eq (convex_halfSpace_im_gt 0).isPreconnected
    (fun z hz => (hDeriv z hz).differentiableAt.differentiableWithinAt)
    (differentiableOn_const _)
  · intro z hz
    rw [(hDeriv z hz).deriv, deriv_const]
  · change 0 < Complex.I.im
    rw [Complex.I_im]
    exact zero_lt_one
  · rfl

/-- The four endpoint limits of a constant Hecke combination give the same
weighted value at every cusp admitting such limits. -/
theorem heckePrimitive_limit_value {ι : Type*} {l : Filter ι} [NeBot l]
    {P : ℂ → ℂ} {z : ι → ℂ} {a b c d : ℂ}
    (hConst : EqOn (heckePrimitive P) (fun _ => heckePrimitive P Complex.I) upperHalfPlaneSet)
    (hIn : ∀ᶠ x in l, z x ∈ upperHalfPlaneSet)
    (ha : Tendsto (fun x => P (z x)) l (𝓝 a))
    (hb : Tendsto (fun x => P (2 * z x)) l (𝓝 b))
    (hc : Tendsto (fun x => P (z x / 2)) l (𝓝 c))
    (hd : Tendsto (fun x => P ((z x + 1) / 2)) l (𝓝 d)) :
    2 * a + (b + (c + d)) = heckePrimitive P Complex.I := by
  have hSum : Tendsto (fun x => heckePrimitive P (z x)) l (𝓝 (2 * a + (b + (c + d)))) :=
    (ha.const_mul 2).add (hb.add (hc.add hd))
  have hEq : (fun x => heckePrimitive P (z x)) =ᶠ[l] (fun _ => heckePrimitive P Complex.I) :=
    hIn.mono fun _ hx => hConst hx
  exact tendsto_nhds_unique hSum (tendsto_const_nhds.congr' hEq.symm)

#print axioms heckePrimitive_eqOn_const
#print axioms heckePrimitive_limit_value

end BSD.Curve389A1
