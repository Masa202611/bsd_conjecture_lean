module

public import BSDPrimeAverage
public import BSDLevelScaling
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! Inversion permutes the nonzero branches by negative reciprocal modulo p. -/

@[expose] public section
namespace BSD

open UpperHalfPlane ModularGroup Finset
open scoped MatrixGroups Matrix

variable {p : ℕ} [Fact p.Prime]

theorem branch_inversion (f : CuspForm (gammaLevel p) 2)
    (j k : ℕ) (h : (j : ZMod p)*k + 1 = 0) (z : ℍ) :
    f (branch p j (S • z)) = (z : ℂ)^2 * f (branch p k z) := by
  have hd : (p : ℤ) ∣ (j : ℤ)*k+1 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp (by push_cast; exact h)
  obtain ⟨t, ht⟩ := hd
  let A : SL(2, ℤ) := ⟨!![(j : ℤ), -t; (p : ℤ), -(k : ℤ)], by
    rw [Matrix.det_fin_two]
    change (j : ℤ)*(-k) - (-t)*p = 1
    linear_combination -ht⟩
  have ha : A ∈ CongruenceSubgroup.Gamma0 p := by
    apply CongruenceSubgroup.Gamma0_mem.mpr
    change ((p : ℤ) : ZMod p) = 0
    simp
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne p
  have hden : denom A (branch p k z) = (z : ℂ) := by
    change (((p : ℤ) : ℝ) : ℂ) * (((z : ℂ) + k) / p) + (((-↑k : ℤ) : ℝ) : ℂ) = _
    push_cast
    field_simp
    ring
  have he : branch p j (S • z) = A • branch p k z := by
    have hc : (j : ℂ)*k+1 = (p : ℂ)*t := by exact_mod_cast ht
    apply UpperHalfPlane.ext
    rw [coe_specialLinearGroup_apply, modular_S_smul]
    change ((-(z : ℂ))⁻¹ + j) / p =
      ((((j : ℤ) : ℝ) : ℂ) * (((z : ℂ) + k) / p) + (((-t : ℤ) : ℝ) : ℂ)) /
        denom A (branch p k z)
    rw [hden]
    push_cast
    rw [inv_neg]
    field_simp
    linear_combination -hc
  rw [he, ← hden]
  simpa only [zpow_ofNat] using! SlashInvariantForm.slash_action_eqn'' f
    (show (A : GL (Fin 2) ℝ) ∈ gammaLevel p from ⟨A, ha, rfl⟩) (branch p k z)

theorem sum_nonzero_inversion (f : CuspForm (gammaLevel p) 2) (z : ℍ) :
    ∑ j ∈ (range p).erase 0, f (branch p j (S • z)) =
      (z : ℂ)^2 * ∑ j ∈ (range p).erase 0, f (branch p j z) := by
  let r (j : ℕ) := (-(j : ZMod p)⁻¹).val
  have hr (j : ℕ) (hj : j ∈ (range p).erase 0) : (j : ZMod p) ≠ 0 := by
    obtain ⟨hne, hl⟩ := mem_erase.mp hj
    intro h
    exact hne (by simpa only [ZMod.val_natCast_of_lt (mem_range.mp hl), ZMod.val_zero]
      using congrArg ZMod.val h)
  have hm (j : ℕ) (hj : j ∈ (range p).erase 0) : r j ∈ (range p).erase 0 := by
    apply mem_erase.mpr
    exact ⟨by simpa [r] using hr j hj, mem_range.mpr (ZMod.val_lt _)⟩
  have hi (j : ℕ) (hj : j ∈ (range p).erase 0) : r (r j) = j := by
    simp [r, ZMod.val_natCast_of_lt (mem_range.mp (mem_erase.mp hj).2)]
  rw [Finset.mul_sum]
  refine sum_bij (fun j _ => r j) hm ?_ ?_ ?_
  · intro i hi' j hj' he
    exact (hi i hi').symm.trans ((congrArg r he).trans (hi j hj'))
  · intro j hj
    exact ⟨r j, hm j hj, hi j hj⟩
  · intro j hj
    exact branch_inversion f j (r j) (by simp [r, hr j hj]) z

#print axioms branch_inversion
#print axioms sum_nonzero_inversion

end BSD
