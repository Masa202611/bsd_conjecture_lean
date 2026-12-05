module

public import Curve389A1PeriodCertificate
public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

/-! The modular-symbol label computed by the winding certificate
identifies a coset modulo left multiplication by the level-389 subgroup. -/

@[expose] public section

namespace BSD.Curve389A1

open scoped MatrixGroups

private theorem projectiveIndex_mod_spec {c d : ℤ} {i : ℕ}
    (hIndex : projectiveIndex c d = some i) :
    (i = 389 ∧ (c : ZMod 389) = 0) ∨
      (i < 389 ∧ (d : ZMod 389) = (c : ZMod 389) * (i : ZMod 389)) := by
  by_cases hC : c % 389 = 0
  · left
    have hZero : (c : ZMod 389) = 0 := by
      simpa only [Int.cast_zero, Int.zero_emod] using
        (ZMod.intCast_eq_intCast_iff' c 0 389).2 (by simpa using hC)
    refine ⟨?_, hZero⟩
    by_cases hD : d % 389 = 0
    · simp [projectiveIndex, hC, hD] at hIndex
    · simpa [projectiveIndex, hC, hD] using hIndex.symm
  · right
    let k := powMod389 (c % 389) 9 387
    have hInv : (c % 389) * k % 389 = 1 := by
      by_contra h
      simp [projectiveIndex, hC, ← show k = powMod389 (c % 389) 9 387 from rfl, h] at hIndex
    have hVal : ((d * k) % 389).toNat = i := by
      simpa [projectiveIndex, hC, ← show k = powMod389 (c % 389) 9 387 from rfl, hInv]
        using hIndex
    have hNonneg : 0 ≤ (d * k) % 389 := Int.emod_nonneg _ (by decide)
    have hLt : (d * k) % 389 < 389 := Int.emod_lt_of_pos _ (by decide)
    have hInteger : (i : ℤ) = (d * k) % 389 := by rw [← hVal, Int.toNat_of_nonneg hNonneg]
    have castMod (n : ℤ) : ((n % 389 : ℤ) : ZMod 389) = (n : ZMod 389) :=
      ZMod.intCast_mod n 389
    have hInvCast : (c : ZMod 389) * (k : ZMod 389) = 1 := by
      simpa only [Int.cast_mul, Int.cast_one, castMod] using
        congrArg (fun n : ℤ => (n : ZMod 389)) hInv
    have hValCast : (i : ZMod 389) = (d : ZMod 389) * (k : ZMod 389) := by
      rw [← Int.cast_natCast (R := ZMod 389), hInteger, castMod, Int.cast_mul]
    refine ⟨by omega, ?_⟩
    calc
      (d : ZMod 389) = (d : ZMod 389) * ((c : ZMod 389) * (k : ZMod 389)) := by
        rw [hInvCast, mul_one]
      _ = (c : ZMod 389) * (i : ZMod 389) := by rw [hValCast]; ring

/-- Equal computed projective labels force the cross product of the two
bottom rows to vanish modulo 389. -/
theorem projectiveIndex_cross_eq {a b c d : ℤ} {i : ℕ}
    (hA : projectiveIndex a b = some i) (hB : projectiveIndex c d = some i) :
    (c : ZMod 389) * (b : ZMod 389) = (d : ZMod 389) * (a : ZMod 389) := by
  rcases projectiveIndex_mod_spec hA with ⟨hIA, hZA⟩ | ⟨hIA, hZA⟩ <;>
    rcases projectiveIndex_mod_spec hB with ⟨hIB, hZB⟩ | ⟨hIB, hZB⟩
  · rw [hZA, hZB, mul_zero, zero_mul]
  · omega
  · omega
  · rw [hZA, hZB]
    ring

/-- Two determinant-one matrices with the same computed label differ by a
left multiplier in `Γ₀(389)`. -/
theorem mul_inv_mem_Gamma0_of_projectiveIndex {A B : SL(2, ℤ)} {i : ℕ}
    (hA : projectiveIndex (A 1 0) (A 1 1) = some i)
    (hB : projectiveIndex (B 1 0) (B 1 1) = some i) :
    B * A⁻¹ ∈ CongruenceSubgroup.Gamma0 389 := by
  rw [CongruenceSubgroup.Gamma0_mem]
  have hEntry : (B * A⁻¹) 1 0 = B 1 0 * A 1 1 - B 1 1 * A 1 0 := by
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv,
      Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
    simp [sub_eq_add_neg]
  rw [hEntry, Int.cast_sub, Int.cast_mul, Int.cast_mul, sub_eq_zero]
  exact projectiveIndex_cross_eq hA hB

#print axioms projectiveIndex_cross_eq
#print axioms mul_inv_mem_Gamma0_of_projectiveIndex

end BSD.Curve389A1
