module

public import BSDGridPrimitive
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-! An explicit finite correction and its preimage under four differences. -/

@[expose] public section
namespace BSD.Grid

open Finset

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

noncomputable def raw (a : ℤ → V) (s : Finset ℕ) (w : ℕ → ℂ) :=
  w 0 • a 0 + ∑ n ∈ s, w n • pair a n

noncomputable def mass (s : Finset ℕ) (w : ℕ → ℂ) : ℂ :=
  w 0 + ∑ n ∈ s, 2 * w n

noncomputable def side (m : ℕ) (s : Finset ℕ) (w : ℕ → ℂ) : ℂ :=
  ∑ n ∈ s, w n * ((n : ℂ)^2 / (m : ℂ)^2)

noncomputable def corrected (a : ℤ → V) (m : ℕ) (s : Finset ℕ) (w : ℕ → ℂ) :=
  raw a s w - (mass s w - 2 * side m s w) • a 0 - side m s w • pair a m

noncomputable def source (a : ℤ → V) (m : ℕ) (s : Finset ℕ) (w : ℕ → ℂ) :=
  ∑ n ∈ s, w n • primitive a m n

theorem synthesis (D : V →ₗ[ℂ] V) (a : ℤ → V) (ha : ∀ i, D (a i) = a i - a (i+1))
    {m : ℕ} (hm : m ≠ 0) (s : Finset ℕ) (w : ℕ → ℂ) :
    D (D (D (D (source a m s w)))) = corrected a m s w := by
  simp only [source, map_sum, map_smul, anchor_eq D a ha _ _ hm]
  have hz : pair a 0 = (2 : ℂ) • a 0 := by simp [pair, two_smul]
  simp only [hz, smul_sub, smul_smul, sum_sub_distrib, ← sum_smul, corrected, raw, mass, side]
  simp only [mul_comm (w _) (2 : ℂ), ← mul_assoc, ← Finset.sum_mul]
  module

noncomputable def op (u : ℝ) : (ℝ → ℂ) →ₗ[ℂ] (ℝ → ℂ) where
  toFun := Scale.diff u
  map_add' f g := by
    funext t
    simp only [Scale.diff, Pi.add_apply, smul_eq_mul]
    ring
  map_smul' c f := by
    funext t
    simp only [Scale.diff, Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
    ring

/-- Each translate includes the change in density. -/
noncomputable def atom (u : ℝ) (b : ℝ → ℂ) (i : ℤ) (t : ℝ) : ℂ :=
  (Real.exp (i*u) : ℂ) * b (Real.exp (i*u) * t)

theorem op_atom (u : ℝ) (b : ℝ → ℂ) (i : ℤ) :
    op u (atom u b i) = atom u b i - atom u b (i+1) := by
  funext t
  change Scale.diff u (atom u b i) t = _
  simp only [Scale.diff, atom, Pi.sub_apply, smul_eq_mul, Int.cast_add, Int.cast_one,
    add_mul, one_mul, Real.exp_add, mul_assoc, Complex.ofReal_mul]
  ring

theorem fourth_difference (u : ℝ) (b : ℝ → ℂ) {m : ℕ} (hm : m ≠ 0)
    (s : Finset ℕ) (w : ℕ → ℂ) :
    (Scale.diff u)^[4] (source (atom u b) m s w) = corrected (atom u b) m s w :=
  synthesis (op u) _ (op_atom u b) hm s w

#print axioms synthesis
#print axioms op_atom
#print axioms fourth_difference

end BSD.Grid
