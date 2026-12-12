module

public import ElevenA1PhaseCancellation

/-! An explicit exponent on the modular group and its generator laws. -/

@[expose] public section

namespace BSD.ElevenA1

open MatrixGroups ModularGroup

def chartAt (n : ℕ) [NeZero n] (g : SL(2, ℤ)) : ZMod n :=
  phaseChart (g 0 0) (g 0 1) (g 1 0) (g 1 1)

def crt : ZMod 12 ≃+* ZMod 3 × ZMod 4 :=
  ZMod.chineseRemainder (show Nat.Coprime 3 4 by decide)

/-- The exponent is recovered from the two local charts by Chinese remaindering. -/
def etaSquareExponent (g : SL(2, ℤ)) : ZMod 12 :=
  crt.symm (chartAt 3 g, chartAt 4 g)

private theorem chart_steps {n : ℕ} [NeZero n] (laws : PhaseLaws n) (g : SL(2, ℤ)) :
    chartAt n (S * g) = chartAt n g - 3 ∧ chartAt n (T * g) = chartAt n g + 1 := by
  have h : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 :=
    (Matrix.det_fin_two _).symm.trans g.property
  have hd : (g 0 0 : ZMod n) * g 1 1 - (g 0 1 : ZMod n) * g 1 0 = 1 := by
    simpa only [map_sub, map_mul, map_one, Int.coe_castRingHom] using
      congrArg (Int.castRingHom (ZMod n)) h
  have H := laws _ _ _ _ hd
  simpa [chartAt, Matrix.SpecialLinearGroup.coe_mul, coe_S, coe_T, Matrix.mul_apply,
    Fin.sum_univ_two] using And.intro H.1 H.2.1

theorem etaSquareExponent_one : etaSquareExponent 1 = 0 := by
  apply crt.injective
  simp [etaSquareExponent, chartAt, phaseChart]

theorem etaSquareExponent_S (g : SL(2, ℤ)) :
    etaSquareExponent (S * g) = etaSquareExponent g - 3 := by
  apply crt.injective
  rw [map_sub, map_ofNat]
  simp only [etaSquareExponent, RingEquiv.apply_symm_apply, (chart_steps phaseLaws_three g).1,
    (chart_steps phaseLaws_four g).1]
  rfl

theorem etaSquareExponent_T (g : SL(2, ℤ)) :
    etaSquareExponent (T * g) = etaSquareExponent g + 1 := by
  apply crt.injective
  rw [map_add, map_one]
  simp only [etaSquareExponent, RingEquiv.apply_symm_apply, (chart_steps phaseLaws_three g).2,
    (chart_steps phaseLaws_four g).2]
  rfl

/-- Cancellation for the explicit exponent on a pair of level-eleven matrices. -/
theorem etaSquareExponent_cancel (g k : SL(2, ℤ)) (ha : k 0 0 = g 0 0)
    (hb : k 0 1 = 11 * g 0 1) (hc : g 1 0 = 11 * k 1 0) (hd : k 1 1 = g 1 1) :
    etaSquareExponent g + etaSquareExponent k = 0 :=
  phase_cancel_eleven etaSquareExponent etaSquareExponent_one etaSquareExponent_S
    etaSquareExponent_T g k ha hb hc hd

#print axioms etaSquareExponent_one
#print axioms etaSquareExponent_S
#print axioms etaSquareExponent_T
#print axioms etaSquareExponent_cancel

end BSD.ElevenA1
