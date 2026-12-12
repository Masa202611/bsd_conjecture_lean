module

public import ElevenA1Local
public import Mathlib.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Basic
import Mathlib.Tactic.FieldSimp

/-! A direct test for the three-division polynomial of 11a1. -/

@[expose] public section
namespace BSD.ElevenA1

open WeierstrassCurve Polynomial

theorem psi_three_eval (x : ℚ) :
    (model ℚ).Ψ₃.eval x = 3*x^4 - 4*x^3 - 60*x^2 - 237*x - 21 := by
  simp [Ψ₃, b₂, b₄, b₆, b₈, model]
  ring

theorem psi_three_parity :
    ∀ a b : ZMod 2, 3*a^4 - 4*a^3*b - 60*a^2*b^2 - 237*a*b^3 - 21*b^4 = 0 →
      a = 0 ∧ b = 0 := by decide

theorem psi_three_no_root (x : ℚ) : (model ℚ).Ψ₃.eval x ≠ 0 := by
  intro h
  rw [psi_three_eval] at h
  let a : ℤ := x.num
  let b : ℤ := x.den
  have hb : (b : ℚ) ≠ 0 := by
    dsimp [b]
    exact_mod_cast x.den_ne_zero
  have hx : (a : ℚ) / (b : ℚ) = x := by
    simpa [a,b] using x.num_div_den
  have he : 3*a^4 - 4*a^3*b - 60*a^2*b^2 - 237*a*b^3 - 21*b^4 = 0 := by
    have hq : 3*(a : ℚ)^4 - 4*a^3*(b : ℚ) - 60*a^2*b^2 - 237*a*b^3 - 21*b^4 = 0 := by
      rw [← hx] at h
      field_simp at h
      ring_nf at h ⊢
      exact h
    exact_mod_cast hq
  have hm := congrArg (Int.castRingHom (ZMod 2)) he
  simp only [map_sub, map_mul, map_pow, map_ofNat, map_zero, Int.coe_castRingHom] at hm
  obtain ⟨ha,hb'⟩ := psi_three_parity _ _ hm
  have hg : Int.gcd a b = 1 := by
    rw [Int.gcd_def]
    simpa only [a, b, Int.natAbs_natCast] using x.reduced
  have hz := Int.gcd_eq_gcd_ab a b
  rw [hg, Nat.cast_one] at hz
  have hh := congrArg (Int.castRingHom (ZMod 2)) hz
  simp [ha, hb'] at hh

theorem three_input :
    ((model ℤ).map (Int.castRingHom ℚ)).Δ ≠ 0 ∧
    ∀ x : ℚ, ((model ℤ).map (Int.castRingHom ℚ)).Ψ₃.eval x ≠ 0 := by
  rw [map_model]
  refine ⟨?_, psi_three_no_root⟩
  norm_num [Δ, b₂, b₄, b₆, b₈, model]

#print axioms psi_three_eval
#print axioms psi_three_parity
#print axioms psi_three_no_root
#print axioms three_input

end BSD.ElevenA1
