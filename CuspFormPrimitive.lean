module

public import Mathlib.NumberTheory.ModularForms.Basic
public import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith

/-! Primitives on the upper half-plane by an increasing family of disks. -/

@[expose] public section

open Complex Filter Metric Set UpperHalfPlane
open scoped Topology

private noncomputable def upperDisk (r : ℝ) : Set ℂ := ball ((r : ℂ) * I) r

private theorem mem_upperDisk {z : ℂ} {r : ℝ} (hr : 0 < r) :
    z ∈ upperDisk r ↔ normSq z < 2 * r * z.im := by
  rw [upperDisk, mem_ball, dist_eq_norm, ← sq_lt_sq₀ (norm_nonneg _) hr.le,
    Complex.sq_norm, normSq_apply, normSq_apply]
  simp only [sub_re, sub_im, mul_re, mul_im, ofReal_re, ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero]
  constructor <;> intro h <;> linarith only [h, show (z.im - r) * (z.im - r) =
    z.im * z.im - 2 * r * z.im + r ^ 2 by ring]

private theorem upperDisk_subset {r : ℝ} (hr : 0 < r) : upperDisk r ⊆ upperHalfPlaneSet := by
  intro z hz
  change 0 < z.im
  have hPos : 0 < (2 * r) * z.im := (normSq_nonneg z).trans_lt ((mem_upperDisk hr).mp hz)
  exact pos_of_mul_pos_right hPos (by positivity : 0 ≤ 2 * r)

/-- A holomorphic function on the upper half-plane has a primitive. On each
disk centered at `r * I` of radius `r > 1`, normalize the disk primitive at `I`.
The normalized primitives agree by uniqueness on their overlaps. -/
theorem DifferentiableOn.isExactOn_upperHalfPlane {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] {f : ℂ → E}
    (hf : DifferentiableOn ℂ f upperHalfPlaneSet) : Complex.IsExactOn f upperHalfPlaneSet := by
  classical
  let R := {r : ℝ // 1 < r}
  have hPos (r : R) : 0 < (r : ℝ) := zero_lt_one.trans r.2
  have hI (r : R) : I ∈ upperDisk r := by
    rw [mem_upperDisk (hPos r), normSq_apply, Complex.I_re, Complex.I_im]
    linarith [r.2]
  have hCover (z : ℂ) (hz : z ∈ upperHalfPlaneSet) : ∃ r : R, z ∈ upperDisk r := by
    change 0 < z.im at hz
    let r : R := ⟨2 + normSq z / (2 * z.im), by
      have := div_nonneg (normSq_nonneg z) (by positivity : 0 ≤ 2 * z.im)
      linarith⟩
    refine ⟨r, (mem_upperDisk (hPos r)).mpr ?_⟩
    change normSq z < 2 * (2 + normSq z / (2 * z.im)) * z.im
    rw [mul_comm 2 _, mul_assoc, add_mul, div_mul_cancel₀ _ (by positivity : 2 * z.im ≠ 0)]
    linarith
  have hLocal (r : R) : ∃ P : ℂ → E, P I = 0 ∧ ∀ z ∈ upperDisk r, HasDerivAt P (f z) z :=
    ((hf.mono (upperDisk_subset (hPos r))).isExactOn_ball).with_val_at I 0
  let P (r : R) := (hLocal r).choose
  have hDP (r : R) : ∀ z ∈ upperDisk r, HasDerivAt (P r) (f z) z := (hLocal r).choose_spec.2
  have hNested {r s : R} (hrs : (r : ℝ) ≤ s) : upperDisk r ⊆ upperDisk s := by
    intro z hz
    exact (mem_upperDisk (hPos s)).mpr (((mem_upperDisk (hPos r)).mp hz).trans_le
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrs zero_le_two)
        ((upperDisk_subset (hPos r) hz : 0 < z.im).le)))
  have hAgree {r s : R} (hrs : (r : ℝ) ≤ s) : EqOn (P r) (P s) (upperDisk r) := by
    have hDs : ∀ z ∈ upperDisk r, HasDerivAt (P s) (f z) z :=
      fun z hz => hDP s z (hNested hrs hz)
    apply isOpen_ball.eqOn_of_deriv_eq (convex_ball _ _).isPreconnected
      (fun z hz => (hDP r z hz).differentiableAt.differentiableWithinAt)
      (fun z hz => (hDs z hz).differentiableAt.differentiableWithinAt)
    · intro z hz
      rw [(hDP r z hz).deriv, (hDs z hz).deriv]
    · exact hI r
    · exact (hLocal r).choose_spec.1.trans (hLocal s).choose_spec.1.symm
  let Q (z : ℂ) := if h : z ∈ upperHalfPlaneSet then P (hCover z h).choose z else 0
  refine ⟨Q, fun z hz => ?_⟩
  let r := (hCover z hz).choose
  have hr : z ∈ upperDisk r := (hCover z hz).choose_spec
  refine (hDP r z hr).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ball.mem_nhds hr] with w hw
  have hw' := upperDisk_subset (hPos r) hw
  have hEq : Q w = P (hCover w hw').choose w := dite_eq_left hw'
  rw [hEq]
  let s := (hCover w hw').choose
  change P s w = P r w
  rcases le_total (s : ℝ) (r : ℝ) with hsr | hrs
  · exact hAgree hsr (hCover w hw').choose_spec
  · exact (hAgree hrs hw).symm

/-- The holomorphy field of a cusp form supplies a primitive on the upper half-plane. -/
theorem CuspForm.exists_complexPrimitive {Γ : Subgroup (GL (Fin 2) ℝ)} {k : ℤ} (f : CuspForm Γ k) :
    ∃ P : ℂ → ℂ, ∀ z ∈ upperHalfPlaneSet, HasDerivAt P (f (ofComplex z)) z :=
  (UpperHalfPlane.mdifferentiable_iff.mp f.holo').isExactOn_upperHalfPlane

#print axioms DifferentiableOn.isExactOn_upperHalfPlane
#print axioms CuspForm.exists_complexPrimitive
