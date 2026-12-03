module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Local point counts for the elliptic curve 11a1

The integral model is the Cremona 11a1 curve (LMFDB 11.a2). At a prime
of good reduction, this file counts the affine solutions over ZMod p,
adds the unique point at infinity, and constructs the good local
polynomial from that count.
-/

@[expose] public section

namespace BSD.ElevenA1

/-- The model y² + y = x³ - x² - 10x - 20 over a commutative ring. -/
def model (R : Type*) [CommRing R] : WeierstrassCurve R :=
  ⟨0, -1, 1, -10, -20⟩

theorem map_model {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    (model R).map f = model S := by
  ext <;> simp [model, map_ofNat]

theorem discriminant : (model ℤ).Δ = -(11 : ℤ) ^ 5 := by
  norm_num [model, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]

theorem discriminant_mod (p : ℕ) : (model (ZMod p)).Δ = -(11 : ZMod p) ^ 5 := by
  rw [← map_model (Int.castRingHom (ZMod p)), WeierstrassCurve.map_Δ, discriminant]
  simp
  norm_num

/-- The cubic equation obtained by homogenizing the Weierstrass equation. -/
def homogeneous {R : Type*} [CommRing R] (x y z : R) : R :=
  y ^ 2 * z + (model R).a₁ * x * y * z + (model R).a₃ * y * z ^ 2 -
    (x ^ 3 + (model R).a₂ * x ^ 2 * z + (model R).a₄ * x * z ^ 2 + (model R).a₆ * z ^ 3)

theorem homogeneous_scale {R : Type*} [CommRing R] (u x y z : R) :
    homogeneous (u * x) (u * y) (u * z) = u ^ 3 * homogeneous x y z := by
  unfold homogeneous
  ring

/-- The affine chart z = 1, with coordinates in the chosen coefficient ring. -/
abbrev AffinePoint (R : Type*) [CommRing R] :=
  { xy : R × R // homogeneous xy.1 xy.2 1 = 0 }

theorem affine_equation_iff {R : Type*} [CommRing R] (x y : R) :
    homogeneous x y 1 = 0 ↔ y ^ 2 + y = x ^ 3 - x ^ 2 - 10 * x - 20 := by
  rw [homogeneous, sub_eq_zero]
  simp [model, sub_eq_add_neg]

theorem at_infinity_iff {K : Type*} [Field K] (x y : K) :
    homogeneous x y 0 = 0 ↔ x = 0 := by
  simp [homogeneous]

/-- For z ≠ 0, dividing both affine coordinates by z gives a point in the z = 1 chart. -/
theorem affine_chart_iff {K : Type*} [Field K] {x y z : K} (hz : z ≠ 0) :
    homogeneous (x / z) (y / z) 1 = 0 ↔ homogeneous x y z = 0 := by
  have h := homogeneous_scale z⁻¹ x y z
  rw [inv_mul_cancel₀ hz] at h
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_comm x, mul_comm y, h, mul_eq_zero]
  simp [hz]

/-- The nonzero homogeneous solutions with z = 0 all represent (0 : 1 : 0). -/
theorem infinity_representative {K : Type*} [Field K] {x y : K}
    (hnonzero : x ≠ 0 ∨ y ≠ 0) (h : homogeneous x y 0 = 0) :
    ∃ u : K, u ≠ 0 ∧ (x, y, (0 : K)) = (u * 0, u * 1, u * 0) := by
  have hx := (at_infinity_iff x y).mp h
  have hy : y ≠ 0 := hnonzero.resolve_left (not_not_intro hx)
  exact ⟨y, hy, by simp [hx]⟩

/-- The points in normalized projective coordinates. The extra value is (0 : 1 : 0). -/
abbrev ProjectivePoint (R : Type*) [CommRing R] := Option (AffinePoint R)

def pointCount (p : ℕ) [NeZero p] : ℕ :=
  Fintype.card (ProjectivePoint (ZMod p))

theorem pointCount_eq_affine_add_one (p : ℕ) [NeZero p] :
    pointCount p = Fintype.card (AffinePoint (ZMod p)) + 1 := by
  exact Fintype.card_option

/-- A prime where this integral model has nonzero reduced discriminant. -/
abbrev GoodPrime (p : ℕ) : Prop :=
  Nat.Prime p ∧ (model (ZMod p)).Δ ≠ 0

theorem goodPrime_iff_ne_eleven {p : ℕ} (hp : p.Prime) : GoodPrime p ↔ p ≠ 11 := by
  let : Fact p.Prime := ⟨hp⟩
  have hcast : (11 : ZMod p) = 0 ↔ p = 11 :=
    (ZMod.natCast_eq_zero_iff 11 p).trans (Nat.prime_dvd_prime_iff_eq hp (by decide))
  simp [GoodPrime, hp, discriminant_mod, hcast]

theorem isElliptic_at_goodPrime {p : ℕ} (h : GoodPrime p) :
    (model (ZMod p)).IsElliptic := by
  let : Fact p.Prime := ⟨h.1⟩
  exact ⟨isUnit_iff_ne_zero.mpr h.2⟩

theorem goodPrime_two : GoodPrime 2 := by decide
theorem goodPrime_three : GoodPrime 3 := by decide
theorem goodPrime_five : GoodPrime 5 := by decide
theorem goodPrime_seven : GoodPrime 7 := by decide
theorem not_goodPrime_eleven : ¬ GoodPrime 11 :=
  fun h => (goodPrime_iff_ne_eleven h.1).mp h rfl

/-- At (5, 5) modulo 11 the quadratic part factors into two distinct tangent lines. -/
theorem split_tangent_at_eleven (u v : ZMod 11) :
    homogeneous (u + 5) (v + 5) 1 = (v - 5 * u) * (v + 5 * u) - u ^ 3 ∧
      (5 : ZMod 11) ≠ -5 := by
  refine ⟨?_, by decide⟩
  calc
    homogeneous (u + 5) (v + 5) 1 = v ^ 2 - 14 * u ^ 2 - u ^ 3 + 11 * v - 55 * u := by
      simp [homogeneous, model]
      ring
    _ = (v - 5 * u) * (v + 5 * u) - u ^ 3 := by
      rw [show (14 : ZMod 11) = 25 by decide, show (11 : ZMod 11) = 0 by decide,
        show (55 : ZMod 11) = 0 by decide]
      ring

theorem pointCount_two : pointCount 2 = 5 := by decide
theorem pointCount_three : pointCount 3 = 5 := by decide
theorem pointCount_five : pointCount 5 = 5 := by decide
theorem pointCount_seven : pointCount 7 = 10 := by decide

/-- The Frobenius trace computed from the point count. -/
def pointTrace (p : ℕ) [NeZero p] : ℤ :=
  (p : ℤ) + 1 - (pointCount p : ℤ)

open Polynomial

/-- The reciprocal Euler factor in a formal variable at a good prime. -/
noncomputable def goodLocalPolynomial (p : ℕ) [NeZero p] (_ : GoodPrime p) : ℤ[X] :=
  1 - C (pointTrace p) * X + C (p : ℤ) * X ^ 2

theorem localPolynomial_two :
    goodLocalPolynomial 2 goodPrime_two = 1 + 2 * X + 2 * X ^ 2 := by
  norm_num [goodLocalPolynomial, pointTrace, pointCount_two, sub_eq_add_neg]

theorem localPolynomial_three :
    goodLocalPolynomial 3 goodPrime_three = 1 + X + 3 * X ^ 2 := by
  norm_num [goodLocalPolynomial, pointTrace, pointCount_three, sub_eq_add_neg]

theorem localPolynomial_five :
    goodLocalPolynomial 5 goodPrime_five = 1 - X + 5 * X ^ 2 := by
  norm_num [goodLocalPolynomial, pointTrace, pointCount_five, sub_eq_add_neg]

theorem localPolynomial_seven :
    goodLocalPolynomial 7 goodPrime_seven = 1 + 2 * X + 7 * X ^ 2 := by
  norm_num [goodLocalPolynomial, pointTrace, pointCount_seven, sub_eq_add_neg]

#print axioms discriminant
#print axioms map_model
#print axioms affine_chart_iff
#print axioms infinity_representative
#print axioms isElliptic_at_goodPrime
#print axioms goodPrime_iff_ne_eleven
#print axioms not_goodPrime_eleven
#print axioms split_tangent_at_eleven
#print axioms localPolynomial_two
#print axioms localPolynomial_three
#print axioms localPolynomial_five
#print axioms localPolynomial_seven

end BSD.ElevenA1
