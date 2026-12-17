module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Two possible ordinates per abscissa, including characteristic two.
At a missing prime we can then bound all its coprime multiples. -/

@[expose] public section
namespace BSD


theorem two_ordinates {K : Type*} [Field K] {y z : K}
    (h : y^2 + y = z^2 + z) : y = z ∨ y = -z-1 := by
  have e : (y-z)*(y+z+1) = 0 := by
    linear_combination h
  rcases mul_eq_zero.mp e with h1 | h1
  · exact Or.inl (sub_eq_zero.mp h1)
  · right
    linear_combination h1

theorem affineCount_le_twice (p : ℕ) [Fact p.Prime] (a b : ℤ) :
    Fintype.card {xy : ZMod p × ZMod p //
      xy.2 ^ 2 + xy.2 = xy.1 ^ 3 + xy.1 ^ 2 + a * xy.1 + b} ≤ 2*p := by
  let S := {xy : ZMod p × ZMod p //
    xy.2 ^ 2 + xy.2 = xy.1 ^ 3 + xy.1 ^ 2 + a * xy.1 + b}
  let tag (y : ZMod p) : Bool := decide (y.val ≤ (-y-1).val)
  let encode (s : S) := (tag s.val.2, s.val.1)
  have inj : Function.Injective encode := by
    rintro ⟨⟨x,y⟩,hy⟩ ⟨⟨w,z⟩,hz⟩ he
    change (tag y, x) = (tag z, w) at he
    obtain ⟨ht, rfl⟩ := Prod.mk.inj he
    have eq : y^2+y = z^2+z := hy.trans hz.symm
    suffices y = z by subst z; rfl
    rcases two_ordinates (K := ZMod p) (y := y) (z := z) eq with h | h
    · exact h
    have h' : -y-1 = z := by rw [h]; ring
    unfold tag at ht
    rw [h', ← h] at ht
    have he : y.val ≤ z.val ↔ z.val ≤ y.val := by simpa using ht
    apply ZMod.val_injective
    omega
  simpa [Fintype.card_prod, ZMod.card, S] using
    Fintype.card_le_of_injective encode inj

theorem trace_envelope (p : ℕ) [Fact p.Prime] (a b : ℤ) (z : ℂ)
    (he : z = (p : ℂ) - Fintype.card {xy : ZMod p × ZMod p //
      xy.2 ^ 2 + xy.2 = xy.1 ^ 3 + xy.1 ^ 2 + a * xy.1 + b}) :
    ‖z‖ ≤ (p : ℝ) := by
  let c := Fintype.card {xy : ZMod p × ZMod p //
    xy.2 ^ 2 + xy.2 = xy.1 ^ 3 + xy.1 ^ 2 + a * xy.1 + b}
  have hb : (c : ℝ) ≤ 2*p := by exact_mod_cast affineCount_le_twice p a b
  have h : z = (((p : ℝ) - c : ℝ) : ℂ) := by simpa [c] using he
  rw [h, Complex.norm_real, Real.norm_eq_abs, abs_le]
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) c]

theorem multiple_envelope (a : ℕ → ℂ)
    (hm : ∀ p k : ℕ, p.Coprime k → a (p*k) = a p * a k)
    {p k : ℕ} (hp : ‖a p‖ ≤ (p : ℝ)) (hc : p.Coprime k) :
    ‖a (p*k)‖ ≤ (p : ℝ) * ‖a k‖ := by
  rw [hm p k hc, norm_mul]
  exact mul_le_mul_of_nonneg_right hp (norm_nonneg _)

#print axioms two_ordinates
#print axioms affineCount_le_twice
#print axioms trace_envelope
#print axioms multiple_envelope

end BSD
