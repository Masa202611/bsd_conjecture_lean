module

public import ElevenA1WeightZero
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Level raising by dilation, with identical automorphy factors. -/

@[expose] public section

namespace BSD

open UpperHalfPlane
open scoped Matrix MatrixGroups

noncomputable def dilate (N : ℕ) [NeZero N] (z : ℍ) : ℍ :=
  ⟨(N : ℂ) * z, by simpa using mul_pos (Nat.cast_pos.mpr (NeZero.pos N) : (0 : ℝ) < N) z.im_pos⟩

theorem dilation_matrix {N : ℕ} [NeZero N] {A : SL(2, ℤ)}
    (hA : A ∈ CongruenceSubgroup.Gamma0 N) :
    ∃ B : SL(2, ℤ), ∀ z : ℍ, dilate N (A • z) = B • dilate N z ∧
      denom B (dilate N z) = denom A z := by
  obtain ⟨c, hc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).mp
    (CongruenceSubgroup.Gamma0_mem.mp hA)
  let B : SL(2, ℤ) := ⟨!![A 0 0, (N : ℤ) * A 0 1; c, A 1 1], by
    have hd := A.property
    rw [Matrix.det_fin_two, hc] at hd
    rw [Matrix.det_fin_two]
    change A 0 0 * A 1 1 - (N : ℤ) * A 0 1 * c = 1
    linear_combination hd⟩
  refine ⟨B, fun z => ⟨?_, ?_⟩⟩
  · apply UpperHalfPlane.ext
    change (N : ℂ) * ((A • z : ℍ) : ℂ) = _
    rw [coe_specialLinearGroup_apply, coe_specialLinearGroup_apply]
    simp [B, dilate, hc, ← mul_div_assoc]
    ring_nf
  · change ((c : ℝ) : ℂ) * ((N : ℂ) * z) + ((A 1 1 : ℝ) : ℂ) =
      ((A 1 0 : ℝ) : ℂ) * z + ((A 1 1 : ℝ) : ℂ)
    rw [hc]
    push_cast
    ring

/-- Any level-one cusp form, evaluated at Nz, transforms at level N. -/
theorem scaled_transform {N : ℕ} [NeZero N] {A : SL(2, ℤ)}
    (hA : A ∈ CongruenceSubgroup.Gamma0 N) {k : ℤ} (f : CuspForm 𝒮ℒ k) (z : ℍ) :
    f (dilate N (A • z)) = denom A z ^ k * f (dilate N z) := by
  obtain ⟨B, hb⟩ := dilation_matrix hA
  rw [(hb z).1, ← (hb z).2]
  exact SlashInvariantForm.slash_action_eqn'' f
    (show (B : GL (Fin 2) ℝ) ∈ 𝒮ℒ from ⟨B, rfl⟩) _

#print axioms dilation_matrix
#print axioms scaled_transform

end BSD
