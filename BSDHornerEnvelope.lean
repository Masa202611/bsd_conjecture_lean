module

public import Curve501029A1Windows
public import BSDTraceEnvelope
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Ring

/-! The two lists bound the coefficients of P and -P from below.
Both derivatives follow from the same input. No real seed is required. -/

@[expose] public section
namespace BSD.Horner

def opposite (a : List ℤ) := a.map fun z => -z

theorem value_opposite (x : ℝ) (a : List ℤ) :
    value x (opposite a) = -value x a := by
  induction a with
  | nil => simp [opposite, value]
  | cons z a ih =>
    change value x (-z :: opposite a) = _
    simp only [value, ih, Int.cast_neg]
    ring

theorem weights_mono {a b : List ℤ} (h : List.Forall₂ (· ≤ ·) a b) (i : ℕ) :
    List.Forall₂ (· ≤ ·) (weights i a) (weights i b) := by
  induction h generalizing i with
  | nil => exact .nil
  | cons h _ ih =>
    exact .cons (mul_le_mul_of_nonneg_left h (Int.natCast_nonneg _)) (ih (i+1))

theorem slope_mono {a b : List ℤ} (h : List.Forall₂ (· ≤ ·) a b) :
    List.Forall₂ (· ≤ ·) (weights 1 a.tail) (weights 1 b.tail) := by
  cases h with
  | nil => exact .nil
  | cons _ h => exact weights_mono h 1

end BSD.Horner

namespace BSD.Curve501029A1
open Horner

def Pass (a : List ℤ) (L R : ℤ) : Prop := 10 < fused L R 1000 10000 0 a

theorem Pass.window {a b : List ℤ} {L R : ℤ} (hz : Pass a L R)
    (h : List.Forall₂ (· ≤ ·) a b) {P : ℝ → ℝ}
    (he : ∀ x, P x = value x b) : Window P L R := by
  refine ⟨a,b,[],0,h,hz,?_⟩
  intro x _ _ _
  simp [value, he x]

structure Scores (lo neg : List ℤ) : Prop where
  a : Pass lo 0 360
  b : Pass lo 360 380
  c : Pass (weights 1 neg.tail) 380 400
  d : Pass neg 400 540
  e : Pass neg 540 880
  f : Pass neg 880 930
  g : Pass (weights 1 lo.tail) 930 950
  h : Pass lo 950 975
  i : Pass lo 975 992

theorem Scores.margins {lo neg a : List ℤ} (s : Scores lo neg)
    (hl : List.Forall₂ (· ≤ ·) lo a)
    (hn : List.Forall₂ (· ≤ ·) neg (opposite a)) :
    Margins (fun x => value x a) := by
  have hp (x : ℝ) : -value x a = value x (opposite a) := (value_opposite x a).symm
  have hd (x : ℝ) : -deriv (fun y => value y a) x =
      value x (weights 1 (opposite a).tail) := by
    rw [← (derivative x (opposite a)).deriv]
    have hfun : (fun y => value y (opposite a)) = -(fun y => value y a) :=
      funext fun y => value_opposite y a
    rw [hfun, deriv.neg]
  exact nine_windows (s.a.window hl (fun _ => rfl)) (s.b.window hl (fun _ => rfl))
    (s.c.window (slope_mono hn) hd) (s.d.window hn hp) (s.e.window hn hp)
    (s.f.window hn hp) (s.g.window (slope_mono hl) (fun x => (derivative x a).deriv))
    (s.h.window hl (fun _ => rfl)) (s.i.window hl (fun _ => rfl))

#print axioms BSD.Horner.value_opposite
#print axioms BSD.Horner.weights_mono
#print axioms BSD.Horner.slope_mono
#print axioms Pass.window
#print axioms Scores.margins

open UpperHalfPlane

theorem prime_multiple {f : Form}
    (hh : GoodHecke 501029 (fun n => (qExpansion 1 f).coeff n))
    (ht : TraceAgreement (model ℤ) f)
    {p k : ℕ} (hpr : p.Prime) (hp : p < 501029) (hc : p.Coprime k) :
    ‖(qExpansion 1 f).coeff (p*k)‖ ≤ (p : ℝ) * ‖(qExpansion 1 f).coeff k‖ := by
  let _ : Fact p.Prime := ⟨hpr⟩
  have ne : ((model ℤ).map (Int.castRingHom (ZMod p))).Δ ≠ 0 := by
    rw [WeierstrassCurve.map_Δ, discriminant, Int.coe_castRingHom]
    intro h
    have hd : p ∣ 501029 := by
      exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp h
    exact hp.ne ((Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) prime501029).mp hd)
  refine BSD.multiple_envelope (fun n => (qExpansion 1 f).coeff n) hh.2.1 ?_ hc
  rw [ht p hpr hp.ne]
  exact BSD.trace_envelope p (-72) 210 _ (trace_from_count (-72) 210 p ne)

#print axioms prime_multiple


theorem envelope_reduction (h : ExactLevelData (model ℤ)) :
    ∃ f : Form, GoodHecke 501029 (fun n => (qExpansion 1 f).coeff n) ∧
      TraceAgreement (model ℤ) f ∧
      ∀ (lo neg a : List ℤ) (Q : ℝ → ℝ), Series f (fun x => value x a) Q →
        Scores lo neg → List.Forall₂ (· ≤ ·) lo a →
        List.Forall₂ (· ≤ ·) neg (opposite a) →
        let L := ModularForm.L (by decide : (0 : ℤ) < 2) f
        analyticOrderAt L 1 ≤ 4 ∧
        (analyticOrderAt L 1 = 4 ↔ L 1 = 0 ∧ iteratedDeriv 2 L 1 = 0) := by
  obtain ⟨f,hf,ht,hs⟩ := series_reduction h
  exact ⟨f,hf,ht,fun _ _ _ _ hq sc hl hn => hs _ _ hq (sc.margins hl hn)⟩

#print axioms envelope_reduction

end BSD.Curve501029A1
