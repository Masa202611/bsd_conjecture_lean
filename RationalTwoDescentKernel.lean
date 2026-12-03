module

public import RationalTwoDescentHalving
public import RationalTwoDescentHom
public import TwoDescentNormCertificate

/-!
# The kernel of rational 2-descent in a cubic field

A square representative gives the norm certificate, which recovers a
rational half. Combined with the descent homomorphism, this gives an
injection on rational points modulo doubles.
-/

@[expose] public section

namespace BSD.TwoDescent

open Module Polynomial WeierstrassCurve WeierstrassCurve.Affine

variable (W : WeierstrassCurve.Affine ℚ) [W.IsElliptic]
variable {K : Type*} [Field K] [CharZero K] [Algebra ℚ K]
variable (basis : Basis (Fin 3) ℚ K) (α : K) (hn : ∀ t : ℚ, algebraMap ℚ K t ≠ α)
variable (hα : ((W.map (algebraMap ℚ K)).twoTorsionPolynomial.toPoly).eval α = 0)
variable (hNorm : ∀ t : ℚ, Algebra.norm ℚ (algebraMap ℚ K t - α) =
  t ^ 3 + completedA W * t ^ 2 + completedB W * t + completedC W)
include basis hα hNorm

/-- The kernel of the descent map consists exactly of doubles. -/
theorem pointSquareClass_eq_one_iff_exists_double (P : W.Point) :
    pointSquareClass W α hn P = 1 ↔ ∃ Q : W.Point, Q + Q = P := by
  constructor
  · intro hP
    cases P with
    | zero => exact ⟨0, zero_add 0⟩
    | some x y hp =>
      change squareClass Kˣ (coordinateUnit α hn x) = 1 at hP
      obtain ⟨z, hz⟩ := (squareClass_eq_one_iff Kˣ (coordinateUnit α hn x)).1 hP
      have hsquare : (z : K) ^ 2 = algebraMap ℚ K x - α := by
        simpa only [Units.val_pow_eq_pow_val, coe_coordinateUnit] using
          congrArg (fun v : Kˣ => (v : K)) hz
      obtain ⟨s₁, s₂, hcert⟩ := exists_norm_halving_certificate basis α
        (completedA W) (completedB W) (completedC W) hNorm
        ((equation_iff_completed W x y).1 hp.1) (z : K) hsquare
      exact exists_half_of_polynomial_certificate W hp hcert
  · rintro ⟨Q, rfl⟩
    exact pointSquareClass_double W α hn hα Q

/-- The map on the quotient by doubles is injective. -/
theorem pointSquareClassOnQuotient_injective :
    Function.Injective (pointSquareClassOnQuotient W α hn hα) := by
  apply (MonoidHom.ker_eq_bot_iff _).1
  apply bot_unique
  intro c hc
  obtain ⟨P, rfl⟩ := QuotientGroup.mk'_surjective
    ((powMonoidHom (α := Multiplicative W.Point) 2).range) c
  change pointSquareClassOnQuotient W α hn hα (squareClass (Multiplicative W.Point) P) = 1 at hc
  rw [pointSquareClassOnQuotient_mk] at hc
  have hk : pointSquareClass W α hn P.toAdd = 1 := hc
  obtain ⟨Q, hQ⟩ := (pointSquareClass_eq_one_iff_exists_double W basis α hn hα hNorm P.toAdd).1 hk
  apply Subgroup.mem_bot.mpr
  change squareClass (Multiplicative W.Point) P = 1
  refine (squareClass_eq_one_iff (Multiplicative W.Point) P).2 ⟨Multiplicative.ofAdd Q, ?_⟩
  rw [pow_two]
  exact hQ

#print axioms pointSquareClass_eq_one_iff_exists_double
#print axioms pointSquareClassOnQuotient_injective

end BSD.TwoDescent
