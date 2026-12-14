module

public import BSDPrimeParity
public import BSDMellinMoments
import Mathlib.Tactic.NormNum

/-! Logarithmic moments on the imaginary axis. The parity test uses
the order of the first nonzero derivative, so it needs no choice of
a symmetric completion. -/

@[expose] public section
namespace BSD

open UpperHalfPlane Complex MeasureTheory Set

variable {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic] {k : ℤ}

noncomputable def axisMoment (f : CuspForm Γ k) (j : ℕ) : ℂ :=
  ∫ t in Ioi (0 : ℝ), Real.log t ^ j • f (ofComplex (I * t))

theorem completed_derivative (hk : 0 < k) (f : CuspForm Γ k) (j : ℕ) :
    iteratedDeriv j (ModularForm.Λ hk f) 1 = axisMoment f j := by
  let P := ModularForm.weakFEPair hk f
  have h := CuspForm.isStrongFEPair hk f
  change iteratedDeriv j P.Λ 1 = _
  rw [h.Λ_eq, iteratedDeriv_mellin_eq_log_moments P.hf_int
    (fun r => h.hf_top (-r)) (fun r => h.hf_zero (-r)), mellin]
  simp only [sub_self, cpow_zero, one_smul]
  rfl

theorem order_ge_iff_moments (hk : 0 < k) (f : CuspForm Γ k) (r : ℕ) :
    (r : ℕ∞) ≤ analyticOrderAt (ModularForm.L hk f) 1 ↔
      ∀ j : ℕ, j < r → axisMoment f j = 0 := by
  rw [order_L_eq_completed, natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero
    ((CuspForm.differentiable_Λ hk f).analyticAt 1)]
  simp only [completed_derivative]

/-- Only indices of the allowed parity have to be tested.
The other moments need not vanish above the first nonzero one. -/
theorem order_ge_iff_parity_moments {p : ℕ} [Fact p.Prime]
    (f : CuspForm (gammaLevel p) 2) (c : ℂ)
    (he : ∀ n : ℕ, n ≠ 0 → (qExpansion 1 f).coeff (p*n) = c * (qExpansion 1 f).coeff n)
    (r : ℕ) :
    (r : ℕ∞) ≤ analyticOrderAt (ModularForm.L (by decide : (0 : ℤ) < 2) f) 1 ↔
      ∀ j : ℕ, j < r → c = (-1 : ℂ)^j → axisMoment f j = 0 := by
  let hk : (0 : ℤ) < 2 := by decide
  constructor
  · exact fun h j hj _ => (order_ge_iff_moments hk f r).mp h j hj
  intro hm
  by_contra! h
  let n := (analyticOrderAt (ModularForm.L hk f) 1).toNat
  have hn : analyticOrderAt (ModularForm.L hk f) 1 = (n : ℕ∞) :=
    (ENat.natCast_toNat (ne_top_of_lt h)).symm
  have hl : n < r := by
    rw [hn] at h
    exact_mod_cast h
  have hz := hm n hl (prime_order_sign f c he hn)
  rw [order_L_eq_completed] at hn
  have ha := (CuspForm.differentiable_Λ hk f).analyticAt 1
  exact ((analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero ha).mp hn).2
    ((completed_derivative hk f n).trans hz)

theorem order_ge_four_iff_pair {p : ℕ} [Fact p.Prime] (f : CuspForm (gammaLevel p) 2)
    (he : ∀ n : ℕ, n ≠ 0 → (qExpansion 1 f).coeff (p*n) = (qExpansion 1 f).coeff n) :
    4 ≤ analyticOrderAt (ModularForm.L (by decide : (0 : ℤ) < 2) f) 1 ↔
      axisMoment f 0 = 0 ∧ axisMoment f 2 = 0 := by
  rw [show (4 : ℕ∞) = ((4 : ℕ) : ℕ∞) by norm_num,
    order_ge_iff_parity_moments f 1 (by simpa using he)]
  constructor
  · exact fun h => ⟨h 0 (by decide) (by norm_num), h 2 (by decide) (by norm_num)⟩
  · rintro ⟨ha,hb⟩ j hj hs
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl|rfl|rfl|rfl
    · exact ha
    · norm_num at hs
    · exact hb
    · norm_num at hs

#print axioms completed_derivative
#print axioms order_ge_iff_moments
#print axioms order_ge_iff_parity_moments
#print axioms order_ge_four_iff_pair

end BSD
