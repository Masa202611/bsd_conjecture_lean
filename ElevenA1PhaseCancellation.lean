module

public import ElevenA1EtaPhase
public import Mathlib.LinearAlgebra.Matrix.FixedDetMatrices

/-! Recover a phase from its two generator laws and cancel it at level eleven. -/

@[expose] public section

namespace BSD.ElevenA1

open MatrixGroups ModularGroup FixedDetMatrices

variable {n : ℕ} [NeZero n]

omit [NeZero n] in
private theorem det_mod (g : SL(2, ℤ)) :
    (g 0 0 : ZMod n) * g 1 1 - (g 0 1 : ZMod n) * g 1 0 = 1 := by
  have h : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 :=
    (Matrix.det_fin_two _).symm.trans g.property
  simpa only [map_sub, map_mul, map_one, Int.coe_castRingHom] using
    congrArg (Int.castRingHom (ZMod n)) h

/-- Uniqueness on the full modular group, using Mathlib's reduction induction. -/
theorem phase_eq_chart (laws : PhaseLaws n) (e : SL(2, ℤ) → ZMod n)
    (h1 : e 1 = 0) (hS : ∀ g, e (S * g) = e g - 3)
    (hT : ∀ g, e (T * g) = e g + 1) (g : SL(2, ℤ)) :
    e g = phaseChart (g 0 0) (g 0 1) (g 1 0) (g 1 1) := by
  induction g using (induction_on one_ne_zero) with
  | h0 A a1 a4 _ a6 =>
    rw [reps_one_id A a1 a4 a6, h1]
    simp [phaseChart]
  | hS B ih =>
    let B : SL(2, ℤ) := B
    change e (S * B) = phaseChart ((S * B) 0 0) ((S * B) 0 1) ((S * B) 1 0) ((S * B) 1 1)
    rw [hS, ih]
    simpa [Matrix.SpecialLinearGroup.coe_mul, coe_S, Matrix.mul_apply, Fin.sum_univ_two]
      using (laws _ _ _ _ (det_mod B)).1.symm
  | hT B ih =>
    let B : SL(2, ℤ) := B
    change e (T * B) = phaseChart ((T * B) 0 0) ((T * B) 0 1) ((T * B) 1 0) ((T * B) 1 1)
    rw [hT, ih]
    simpa [Matrix.SpecialLinearGroup.coe_mul, coe_T, Matrix.mul_apply, Fin.sum_univ_two]
      using (laws _ _ _ _ (det_mod B)).2.1.symm

/-- The second matrix acts on the rescaled argument. -/
theorem phase_cancel_mod (laws : PhaseLaws n) (h11 : (11 : ZMod n) = -1)
    (e : SL(2, ℤ) → ZMod n) (h1 : e 1 = 0)
    (hS : ∀ g, e (S * g) = e g - 3) (hT : ∀ g, e (T * g) = e g + 1)
    (g k : SL(2, ℤ)) (ha : k 0 0 = g 0 0) (hb : k 0 1 = 11 * g 0 1)
    (hc : g 1 0 = 11 * k 1 0) (hd : k 1 1 = g 1 1) :
    e g + e k = 0 := by
  have hc' : (k 1 0 : ZMod n) = -(g 1 0 : ZMod n) := by
    rw [hc, Int.cast_mul, Int.cast_ofNat, h11, neg_one_mul, neg_neg]
  rw [phase_eq_chart laws e h1 hS hT g, phase_eq_chart laws e h1 hS hT k,
    ha, hb, hd, Int.cast_mul, Int.cast_ofNat, h11, neg_one_mul, hc',
    (laws _ _ _ _ (det_mod g)).2.2, add_neg_cancel]

/-- A phase with the eta-square generator laws cancels modulo twelve. -/
theorem phase_cancel_eleven (e : SL(2, ℤ) → ZMod 12) (h1 : e 1 = 0)
    (hS : ∀ g, e (S * g) = e g - 3) (hT : ∀ g, e (T * g) = e g + 1)
    (g k : SL(2, ℤ)) (ha : k 0 0 = g 0 0) (hb : k 0 1 = 11 * g 0 1)
    (hc : g 1 0 = 11 * k 1 0) (hd : k 1 1 = g 1 1) :
    e g + e k = 0 := by
  have project {m : ℕ} [NeZero m] (laws : PhaseLaws m) (hm : (11 : ZMod m) = -1)
      (f : ZMod 12 →+* ZMod m) : f (e g + e k) = 0 := by
    rw [map_add]
    exact phase_cancel_mod laws hm (fun x => f (e x)) (by simp [h1])
      (fun x => by simp [hS, map_ofNat]) (fun x => by simp [hT]) g k ha hb hc hd
  let E := ZMod.chineseRemainder (show Nat.Coprime 3 4 by decide)
  apply E.injective
  rw [map_zero]
  exact Prod.ext (project phaseLaws_three (by decide) ((RingHom.fst _ _).comp E.toRingHom))
    (project phaseLaws_four (by decide) ((RingHom.snd _ _).comp E.toRingHom))

#print axioms phase_cancel_eleven
#print axioms phase_eq_chart
#print axioms phase_cancel_mod

end BSD.ElevenA1
