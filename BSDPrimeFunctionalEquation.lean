module

public import BSDPrimeFricke
public import Mathlib.NumberTheory.ModularForms.LFunction
import Mathlib.Tactic.FieldSimp

/-! The sign and scaling in the functional equation come from the U-eigenvalue. -/

@[expose] public section
namespace BSD

open UpperHalfPlane ModularGroup Complex MeasureTheory
open scoped MatrixGroups

variable {p : ℕ} [Fact p.Prime] (f : CuspForm (gammaLevel p) 2)
local notation "hk" => (by decide : (0 : ℤ) < 2)

theorem prime_mellin_scaling (c : ℂ)
    (he : ∀ n : ℕ, (qExpansion 1 f).coeff (p*n) = c * (qExpansion 1 f).coeff n)
    (s : ℂ) :
    (p : ℂ) * ((p : ℂ)^(-s) * mellin (ModularForm.weakFEPair hk f).g s) =
      -c * ModularForm.Λ hk f s := by
  let P := ModularForm.weakFEPair hk f
  have hp : (0 : ℝ) < p := Nat.cast_pos.mpr (NeZero.pos p)
  have hscale := mellin_comp_mul_left P.g s hp
  rw [Complex.ofReal_natCast, smul_eq_mul] at hscale
  change (p : ℂ) * ((p : ℂ)^(-s) * mellin P.g s) = -c * P.Λ s
  rw [← hscale, (CuspForm.isStrongFEPair hk f).Λ_eq,
    ← smul_eq_mul, ← smul_eq_mul (-c), ← mellin_const_smul, ← mellin_const_smul]
  unfold mellin
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  change 0 < t at ht
  have h1 : 0 < (I * (t : ℂ)).im := by simpa
  have h2 : 0 < (I * ((↑((p : ℝ)*t)) : ℂ)).im := by simpa using mul_pos hp ht
  have hd : ofComplex (I * (↑((p : ℝ)*t) : ℂ)) = dilate p (ofComplex (I * t)) := by
    apply UpperHalfPlane.ext
    simp only [dilate, ofComplex_apply_of_im_pos h1, ofComplex_apply_of_im_pos h2]
    push_cast
    ring
  apply congrArg (fun a : ℂ => (t : ℂ) ^ (s - 1) • a)
  change (p : ℂ) * CuspForm.translate f (S : GL (Fin 2) ℝ)
    (ofComplex (I * (↑((p : ℝ)*t) : ℂ))) = -c * f (ofComplex (I * t))
  rw [hd, neg_mul]
  exact primeFricke_eigen f c he _

theorem prime_functional_equation (c : ℂ)
    (he : ∀ n : ℕ, (qExpansion 1 f).coeff (p*n) = c * (qExpansion 1 f).coeff n)
    (s : ℂ) :
    ModularForm.Λ hk f (2-s) = c * ((p : ℂ)^s / p) * ModularForm.Λ hk f s := by
  let P := ModularForm.weakFEPair hk f
  have h := P.functional_equation s
  rw [(CuspForm.isStrongFEPair hk f).symm_Λ_eq] at h
  change P.Λ (((2 : ℤ) : ℂ) - s) = I ^ (2 : ℤ) • mellin P.g s at h
  norm_num [Complex.I_sq, smul_eq_mul] at h
  change P.Λ (2-s) = c * ((p : ℂ)^s / p) * P.Λ s
  rw [h]
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne p
  have hn : (p : ℂ)^s ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl hp)
  have hm := prime_mellin_scaling f c he s
  change (p : ℂ) * ((p : ℂ)^(-s) * mellin P.g s) = -c * P.Λ s at hm
  rw [cpow_neg] at hm
  field_simp at hm ⊢
  linear_combination -hm

#print axioms prime_mellin_scaling
#print axioms prime_functional_equation

end BSD
