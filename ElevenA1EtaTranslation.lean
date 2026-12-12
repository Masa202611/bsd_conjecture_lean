module

public import ElevenA1EtaMellin
import Mathlib.Tactic.Ring

/-! Translation by one for the analytic level-eleven eta product. -/

@[expose] public section

namespace BSD.ElevenA1

open Complex

/-- Translation contributes one twelfth of a turn to the square of eta. -/
theorem eta_square_translate (z : ℂ) :
    ModularForm.eta (z + 1) ^ 2 =
      exp (2 * Real.pi * I / 12) * ModularForm.eta z ^ 2 := by
  have hq : etaQ (2 * Real.pi) 1 (z + 1) = etaQ (2 * Real.pi) 1 z := by
    simp [etaQ, mul_add, exp_add, exp_two_pi_mul_I]
  rw [← etaEulerProduct_eq_eta, ← etaEulerProduct_eq_eta, etaEulerProduct, etaEulerProduct, hq,
    mul_pow, mul_pow, ← mul_assoc]
  congr 1
  simp only [etaQ, ← exp_natCast_mul, ← exp_add, ofReal_mul, ofReal_ofNat]
  congr 1
  ring

/-- The shifts by one and eleven give a full turn, hence period one. -/
theorem eta_product_periodic : Function.Periodic
    (fun z : ℂ => ModularForm.eta z ^ 2 * ModularForm.eta (11 * z) ^ 2) 1 := by
  have shift (z : ℂ) (n : ℕ) : ModularForm.eta (z + n) ^ 2 =
      exp (2 * Real.pi * I / 12) ^ n * ModularForm.eta z ^ 2 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, ← add_assoc, eta_square_translate, ih, pow_succ' _ n, ← mul_assoc]
  intro z
  change ModularForm.eta (z + 1) ^ 2 * ModularForm.eta (11 * (z + 1)) ^ 2 = _
  rw [eta_square_translate, show 11 * (z + 1) = 11 * z + ((11 : ℕ) : ℂ) by norm_num; ring,
    shift, mul_mul_mul_comm, ← pow_succ', ← exp_natCast_mul]
  rw [show ((↑(11 + 1 : ℕ) : ℂ) * (2 * Real.pi * I / 12)) = 2 * Real.pi * I by
    norm_num
    ring, exp_two_pi_mul_I, one_mul]

#print axioms eta_square_translate
#print axioms eta_product_periodic

end BSD.ElevenA1
