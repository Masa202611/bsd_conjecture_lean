module

public import ElevenA1UnitReduction
public import ElevenA1RealRoot
public import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
import Mathlib.Tactic.NormNum

/-!
# The norm-one unit group of the cubic descent field

Dirichlet's unit theorem gives a single generator modulo signs. Dividing out the
norm sign gives a generator for the norm-one units, as needed for the 2-descent.
-/

@[expose] public section

namespace BSD.ElevenA1

open NumberField NumberField.InfinitePlace

local instance : NumberField DescentField where
  to_charZero := descentField_charZero
  to_finiteDimensional := Module.Finite.of_basis descentBasis

private theorem descentField_unitRank : NumberField.Units.rank DescentField = 1 := by
  classical
  let : Subsingleton (DescentField →+* ℝ) := subsingleton_descentField_to_orderedField
  let f : {φ : DescentField →+* ℂ // ComplexEmbedding.IsReal φ} → (DescentField →+* ℝ) :=
    fun φ => φ.property.embedding
  have hf : Function.Injective f := by
    intro φ ψ h
    apply Subtype.ext
    apply RingHom.ext
    intro z
    have hz := DFunLike.congr_fun h z
    simpa only [f, ComplexEmbedding.IsReal.coe_embedding_apply] using
      congrArg (fun r : ℝ => (r : ℂ)) hz
  have hr : Fintype.card {φ : DescentField →+* ℂ // ComplexEmbedding.IsReal φ} ≤ 1 :=
    Fintype.card_le_one_iff.mpr (fun φ ψ => hf (Subsingleton.elim _ _))
  rw [card_real_embeddings] at hr
  have hd := card_add_two_mul_card_eq_rank (K := DescentField)
  rw [descentField_finrank] at hd
  rw [NumberField.Units.rank, card_eq_nrRealPlaces_add_nrComplexPlaces]
  omega

private theorem descentNorm_neg_one : Algebra.norm ℤ (-1 : DescentIntegers) = -1 := by
  have h := Algebra.norm_algebraMap_of_basis integerBasis (-1 : ℤ)
  rw [map_neg, map_one, Fintype.card_fin] at h
  norm_num at h
  exact h

/-- Every norm-one unit in this cubic field is an integral power of a single unit. -/
theorem norm_one_descent_units_cyclic : ∃ e : DescentIntegersˣ,
    Algebra.norm ℤ e.val = 1 ∧
      ∀ u : DescentIntegersˣ, Algebra.norm ℤ u.val = 1 → ∃ n : ℤ, u = e ^ n := by
  classical
  let R := @RingOfIntegers.equiv DescentField _ DescentIntegers _ _
    (integralClosure.isIntegralClosure ℤ DescentField)
  let τ := Units.mapEquiv R.toMulEquiv
  let N : DescentIntegersˣ →* ℤˣ := Units.map (Algebra.norm ℤ)
  let ι : ℤˣ →* DescentIntegersˣ := Units.map (Int.castRingHom DescentIntegers).toMonoidHom
  let σ : DescentIntegersˣ →* DescentIntegersˣ := MonoidHom.id _ / ι.comp N
  have hfixed (u : DescentIntegersˣ) (hu : Algebra.norm ℤ u.val = 1) : σ u = u := by
    have hN : N u = 1 := Units.ext hu
    simp [σ, hN]
  have hNneg : N (-1) = -1 := Units.ext descentNorm_neg_one
  have hιneg : ι (-1) = -1 := Units.map_neg_one (Int.castRingHom DescentIntegers)
  have hNι (v : ℤˣ) : N (ι v) = v := by
    rcases Int.isUnit_iff.mp v.isUnit with h | h
    · rw [show v = 1 from Units.ext h, map_one, map_one]
    · rw [show v = -1 from Units.ext h, hιneg, hNneg]
  have hkillNeg : σ (-1) = 1 := by simp [σ, hNneg, hιneg]
  have hτneg : τ (-1) = -1 := by
    change Units.map R.toMonoidHom (-1) = -1
    exact Units.map_neg_one R
  let i : Fin (NumberField.Units.rank DescentField) := ⟨0, by rw [descentField_unitRank]; decide⟩
  have huniv : (Finset.univ : Finset (Fin (NumberField.Units.rank DescentField))) = {i} := by
    ext j
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    apply Fin.ext
    have hj : j.val < 1 := lt_of_lt_of_eq j.isLt descentField_unitRank
    change j.val = 0
    omega
  let e := σ (τ (NumberField.Units.fundSystem DescentField i))
  have he : N e = 1 := by simp [e, σ, hNι]
  refine ⟨e, congrArg Units.val he, ?_⟩
  intro u hu
  obtain ⟨⟨ζ, a⟩, ha, _⟩ := NumberField.Units.exist_unique_eq_mul_prod DescentField (τ.symm u)
  change τ.symm u = (ζ : (RingOfIntegers DescentField)ˣ) *
    ∏ j, NumberField.Units.fundSystem DescentField j ^ a j at ha
  rw [huniv, Finset.prod_singleton] at ha
  have ha' := congrArg (fun v => σ (τ v)) ha
  have htors : σ (τ (ζ : (RingOfIntegers DescentField)ˣ)) = 1 := by
    have hodd : Odd (Module.finrank ℚ DescentField) := by rw [descentField_finrank]; decide
    rcases NumberField.Units.torsion_eq_one_or_neg_one_of_odd_finrank hodd ζ with hζ | hζ
    · simp [hζ]
    · rw [hζ, hτneg, hkillNeg]
  refine ⟨a i, ?_⟩
  simpa only [e, MulEquiv.apply_symm_apply, map_mul, map_zpow, htors, one_mul, hfixed u hu] using ha'

/-- Every rational point of 11a1 has a rational half. -/
theorem exists_rational_double (P : RationalPoints) : ∃ Q : RationalPoints, Q + Q = P := by
  obtain ⟨e, _, he⟩ := norm_one_descent_units_cyclic
  exact exists_rational_double_of_norm_one_units_cyclic e he P

#print axioms norm_one_descent_units_cyclic
#print axioms exists_rational_double

end BSD.ElevenA1
