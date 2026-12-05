module

public import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The integral character compatibility for the polynomial presentation of `C₅`. -/

@[expose] public section

namespace BSD.CyclicFive

open Polynomial

noncomputable section

variable (A : Type*) [CommRing A]

/-- The fifth cyclotomic polynomial, written as a norm sum. -/
def normPolynomial : A[X] := X ^ 4 + X ^ 3 + X ^ 2 + X + 1

/-- The relation satisfied by a generator of the cyclic group of order five. -/
def generatorRelation : A[X] := X ^ 5 - 1

theorem generatorRelation_factor : generatorRelation A = (X - C 1) * normPolynomial A := by
  unfold generatorRelation normPolynomial
  rw [map_one]
  ring

/-- The polynomial presentation of the group ring on a cyclic generator. -/
abbrev GroupRing := AdjoinRoot (generatorRelation A)

abbrev Cyclotomic := AdjoinRoot (normPolynomial A)

abbrev Residue := A ⧸ Ideal.span ({(5 : A)} : Set A)

variable {A}

/-- Specialize the generator to one. -/
def augmentation : GroupRing A →+* A :=
  AdjoinRoot.lift (RingHom.id A) 1 (by simp [generatorRelation])

/-- Specialize the generator to the class of `X` in the cyclotomic quotient. -/
def cyclotomicComponent : GroupRing A →+* Cyclotomic A :=
  AdjoinRoot.lift (AdjoinRoot.of (normPolynomial A)) (AdjoinRoot.root (normPolynomial A)) (by
    rw [generatorRelation_factor, eval₂_mul, AdjoinRoot.eval₂_root, mul_zero])

/-- Reduce the cyclotomic coefficient modulo five and send the root to one. -/
def cyclotomicResidue : Cyclotomic A →+* Residue A :=
  AdjoinRoot.lift (Ideal.Quotient.mk (Ideal.span ({(5 : A)} : Set A))) 1 (by
    rw [eval₂_at_one]
    have h : (normPolynomial A).eval 1 = 5 := by norm_num [normPolynomial]
    rw [h]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _)))

@[simp] theorem augmentation_mk (f : A[X]) :
    augmentation (AdjoinRoot.mk (generatorRelation A) f) = f.eval 1 := by
  simp [augmentation, AdjoinRoot.lift_mk]

@[simp] theorem cyclotomicComponent_mk (f : A[X]) :
    cyclotomicComponent (AdjoinRoot.mk (generatorRelation A) f) = AdjoinRoot.mk (normPolynomial A) f := by
  rw [cyclotomicComponent, AdjoinRoot.lift_mk, ← AdjoinRoot.algebraMap_eq, ← aeval_def,
    AdjoinRoot.aeval_eq]

@[simp] theorem cyclotomicResidue_mk (f : A[X]) :
    cyclotomicResidue (AdjoinRoot.mk (normPolynomial A) f) =
      Ideal.Quotient.mk (Ideal.span ({(5 : A)} : Set A)) (f.eval 1) := by
  rw [cyclotomicResidue, AdjoinRoot.lift_mk, eval₂_at_one]

/-- A pair of components comes from the group ring exactly when the two
reductions agree. The lift is unique when multiplication by five is injective. -/
theorem components_exist_iff (a : A) (b : Cyclotomic A) :
    (∃ x : GroupRing A, augmentation x = a ∧ cyclotomicComponent x = b) ↔
      Ideal.Quotient.mk (Ideal.span ({(5 : A)} : Set A)) a = cyclotomicResidue b := by
  constructor
  · rintro ⟨x, rfl, rfl⟩
    obtain ⟨f, rfl⟩ := AdjoinRoot.mk_surjective x
    simp
  · obtain ⟨f, rfl⟩ := AdjoinRoot.mk_surjective b
    intro h
    rw [cyclotomicResidue_mk, Ideal.Quotient.eq, Ideal.mem_span_singleton] at h
    obtain ⟨c, hc⟩ := h
    refine ⟨AdjoinRoot.mk (generatorRelation A) (f + C c * normPolynomial A), ?_, ?_⟩
    · rw [augmentation_mk, eval_add, eval_mul, eval_C]
      have hEval : (normPolynomial A).eval 1 = 5 := by norm_num [normPolynomial]
      rw [hEval, mul_comm c, ← hc]
      ring
    · rw [cyclotomicComponent_mk, map_add, map_mul, AdjoinRoot.mk_self, mul_zero, add_zero]

theorem components_injective (hFive : ∀ x : A, (5 : A) * x = 0 → x = 0) :
    Function.Injective (fun x : GroupRing A => (augmentation x, cyclotomicComponent x)) := by
  intro x y hxy
  obtain ⟨f, rfl⟩ := AdjoinRoot.mk_surjective x
  obtain ⟨g, rfl⟩ := AdjoinRoot.mk_surjective y
  have hAug : f.eval 1 = g.eval 1 := by simpa using congrArg Prod.fst hxy
  have hCyc : AdjoinRoot.mk (normPolynomial A) (f - g) = 0 := by
    rw [map_sub, sub_eq_zero]
    simpa using congrArg Prod.snd hxy
  obtain ⟨d, hd⟩ := AdjoinRoot.mk_eq_zero.mp hCyc
  have hZero : (5 : A) * d.eval 1 = 0 := by
    have h := congrArg (fun q : A[X] => q.eval 1) hd
    have hEval : (normPolynomial A).eval 1 = 5 := by norm_num [normPolynomial]
    change (f - g).eval 1 = (normPolynomial A * d).eval 1 at h
    rw [eval_sub, eval_mul, hAug, sub_self, hEval] at h
    exact h.symm
  obtain ⟨e, he⟩ := dvd_iff_isRoot.mpr (show IsRoot d 1 from hFive _ hZero)
  suffices hh : AdjoinRoot.mk (generatorRelation A) (f - g) = 0 by
    rwa [map_sub, sub_eq_zero] at hh
  apply AdjoinRoot.mk_eq_zero.mpr
  refine ⟨e, ?_⟩
  rw [hd, he, generatorRelation_factor, ← mul_assoc, mul_comm (normPolynomial A) _]

#print axioms generatorRelation_factor
#print axioms components_exist_iff
#print axioms components_injective

end

end BSD.CyclicFive
