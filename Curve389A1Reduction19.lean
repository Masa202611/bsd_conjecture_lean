module

public import Curve389A1Prime19
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.OrderOfElement
import BSDLocalDivisibility
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

/-! The localization of the two specified rational points at 19, modulo five. -/

@[expose] public section

namespace BSD.Curve389A1

open WeierstrassCurve.Affine

local instance : Fact (Nat.Prime 19) := ⟨by decide⟩
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

local notation "W₁₉" => WeierstrassCurve.toAffine (model (ZMod 19))

local instance : (model (ZMod 19)).IsElliptic :=
  (model (ZMod 19)).isElliptic_iff.mpr (by decide)

private theorem model19_nonsingular {x y : ZMod 19}
    (h : y ^ 2 + y = x ^ 3 + x ^ 2 - 2 * x) : (W₁₉).Nonsingular x y := by
  apply ((W₁₉).equation_iff_nonsingular_of_Δ_ne_zero (by decide)).mp
  exact ((W₁₉).equation_iff x y).mpr (by simpa [model, sub_eq_add_neg] using h)

/-- The reduction of the rational point `(0,0)`. -/
def reducedP1 : (W₁₉).Point := .some 0 0 (by apply model19_nonsingular; decide)

/-- The reduction of the rational point `(1,0)`. -/
def reducedP2 : (W₁₉).Point := .some 1 0 (by apply model19_nonsingular; decide)

private def Q : (W₁₉).Point := .some 3 13 (by apply model19_nonsingular; decide)

private theorem add_coordinates {x₁ y₁ x₂ y₂ x₃ y₃ : ZMod 19}
    {h₁ : (W₁₉).Nonsingular x₁ y₁} {h₂ : (W₁₉).Nonsingular x₂ y₂}
    {h₃ : (W₁₉).Nonsingular x₃ y₃}
    (hvalid : ¬(x₁ = x₂ ∧ y₁ = (W₁₉).negY x₂ y₂))
    (hx : (W₁₉).addX x₁ x₂ ((W₁₉).slope x₁ x₂ y₁ y₂) = x₃)
    (hy : (W₁₉).addY x₁ x₂ y₁ ((W₁₉).slope x₁ x₂ y₁ y₂) = y₃) :
    Point.some x₁ y₁ h₁ + Point.some x₂ y₂ h₂ = Point.some x₃ y₃ h₃ := by
  rw [Point.add_some hvalid]
  rw [Point.some.injEq]
  exact ⟨hx, hy⟩

private theorem three_smul_reduced : (3 : ℕ) • reducedP1 = Q ∧ (3 : ℕ) • reducedP2 = Q := by
  let p11 : (W₁₉).Point := .some 3 5 (by apply model19_nonsingular; decide)
  let p22 : (W₁₉).Point := .some 6 3 (by apply model19_nonsingular; decide)
  have h11 : reducedP1 + reducedP1 = p11 := by
    apply add_coordinates <;> decide +kernel
  have h22 : reducedP2 + reducedP2 = p22 := by
    apply add_coordinates <;> decide +kernel
  have h111 : p11 + reducedP1 = Q := by
    apply add_coordinates <;> decide +kernel
  have h222 : p22 + reducedP2 = Q := by
    apply add_coordinates <;> decide +kernel
  constructor
  · rw [show (3 : ℕ) • reducedP1 = (reducedP1 + reducedP1) + reducedP1 by abel, h11, h111]
  · rw [show (3 : ℕ) • reducedP2 = (reducedP2 + reducedP2) + reducedP2 by abel, h22, h222]

private theorem fifteen_kills (x : (W₁₉).Point) : (15 : ℕ) • x = 0 := by
  simpa only [pointCount_nineteen] using (card_nsmul_eq_zero' (x := x))

private theorem order_Q : addOrderOf Q = 5 := by
  apply addOrderOf_eq_prime
  · rw [← three_smul_reduced.1, smul_smul]
    exact fifteen_kills reducedP1
  · exact Point.some_ne_zero _

/-- The kernel of reduction modulo five on the integer span of the two
specified points. This statement detects divisibility in the finite local group. -/
theorem reduction_mem_five_multiples_iff (u v : ℤ) :
    (∃ y : (W₁₉).Point, (5 : ℕ) • y = u • reducedP1 + v • reducedP2) ↔
      (5 : ℤ) ∣ u + v := by
  let x := u • reducedP1 + v • reducedP2
  have commute (n : ℤ) (P : (W₁₉).Point) :
      (3 : ℕ) • (n • P) = n • ((3 : ℕ) • P) := by
    simp only [← natCast_zsmul, ← mul_zsmul]
    rw [mul_comm]
  have hThree : (3 : ℕ) • x = (u + v) • Q := by
    change (3 : ℕ) • (u • reducedP1 + v • reducedP2) = _
    rw [nsmul_add, commute u reducedP1, commute v reducedP2, three_smul_reduced.1,
      three_smul_reduced.2, add_zsmul]
  have hDvd : (u + v) • Q = 0 ↔ (5 : ℤ) ∣ u + v := by
    rw [← addOrderOf_dvd_iff_zsmul_eq_zero, order_Q]
    norm_num
  have hann (P : (W₁₉).Point) : ((5 : ℤ) * 3) • P = 0 := by
    exact (natCast_zsmul P 15).trans (fifteen_kills P)
  have h := LocalDivisibility.exists_zsmul_eq_iff_of_mul_zsmul_eq_zero
    (show IsCoprime (5 : ℤ) 3 from ⟨-1, 2, by decide⟩) hann x
  change (∃ y, ((5 : ℕ) : ℤ) • y = x) ↔ ((3 : ℕ) : ℤ) • x = 0 at h
  simp only [natCast_zsmul, hThree] at h
  exact h.trans hDvd

/-- A trace satisfying restriction followed by trace equals doubling
reflects divisibility by five. This is the prime-to-five descent needed when
passing from the prime field to a quadratic residue field. -/
theorem five_divisibility_of_quadratic_trace {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (res : G →+ H) (trace : H →+ G) (h : ∀ x : G, trace (res x) = (2 : ℕ) • x) (x : G) :
    (∃ y : H, (5 : ℕ) • y = res x) ↔ (∃ y : G, (5 : ℕ) • y = x) := by
  have htrace (z : G) : trace (res z) = (2 : ℤ) • z := (h z).trans (natCast_zsmul z 2).symm
  have hdescent := LocalDivisibility.exists_zsmul_eq_map_iff_of_coprime_trace
    (show IsCoprime (5 : ℤ) 2 from ⟨-1, 3, by decide⟩) res trace htrace x
  change (∃ y : H, ((5 : ℕ) : ℤ) • y = res x) ↔ (∃ y : G, ((5 : ℕ) : ℤ) • y = x) at hdescent
  simpa only [natCast_zsmul] using hdescent

/-- The coefficient sum modulo five for the two-point lattice. -/
def sumModFive : ℤ × ℤ →+ ZMod 5 where
  toFun uv := (uv.1 + uv.2 : ℤ)
  map_zero' := by simp
  map_add' uv xy := by
    change ((uv.1 + xy.1 + (uv.2 + xy.2) : ℤ) : ZMod 5) = _
    push_cast
    abel

/-- The coefficient lattice of combinations that reduce to five multiples. -/
def reductionKernel19 : AddSubgroup (ℤ × ℤ) := sumModFive.ker

theorem mem_reductionKernel19 (u v : ℤ) : (u, v) ∈ reductionKernel19 ↔
    ∃ y : (W₁₉).Point, (5 : ℕ) • y = u • reducedP1 + v • reducedP2 := by
  change ((u + v : ℤ) : ZMod 5) = 0 ↔ _
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd (u + v) 5).trans
    (reduction_mem_five_multiples_iff u v).symm

/-- This is the index on the coefficient lattice of `P₁,P₂`. -/
theorem reductionKernel19_index : reductionKernel19.index = 5 := by
  change sumModFive.ker.index = 5
  rw [AddSubgroup.index_ker, sumModFive.range_eq_top_of_surjective]
  · rw [AddSubgroup.card_top, Nat.card_eq_fintype_card, ZMod.card]
  · intro z
    refine ⟨(z.cast, 0), ?_⟩
    change (((z.cast : ℤ) + 0 : ℤ) : ZMod 5) = z
    rw [add_zero, ZMod.intCast_zmod_cast]

#print axioms reduction_mem_five_multiples_iff
#print axioms five_divisibility_of_quadratic_trace
#print axioms mem_reductionKernel19
#print axioms reductionKernel19_index

end BSD.Curve389A1
