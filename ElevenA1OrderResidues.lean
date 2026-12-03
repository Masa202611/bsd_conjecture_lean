module

public import ElevenA1OrderNorm
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Tactic.NormNum

/-!
# Denominator obstructions for the cubic order

At 2 the seven nonzero residue triples give noninteger norms. At 11
two trace constraints force the single residue direction `(4, 3, 1)`.
-/

@[expose] public section

namespace BSD.ElevenA1

theorem parity_split (a : ℤ) : ∃ q : ℤ, ∃ r : Fin 2, a = 2 * q + (r.val : ℤ) := by
  refine ⟨a / 2, ⟨(a % 2).toNat, by omega⟩, ?_⟩
  change a = 2 * (a / 2) + ((a % 2).toNat : ℤ)
  omega

theorem half_norm_den_eq_one (a b c : Fin 2)
    (h : (orderNormForm ((a.val : ℚ) / 2) ((b.val : ℚ) / 2) ((c.val : ℚ) / 2)).den = 1) :
    a = 0 ∧ b = 0 ∧ c = 0 :=
  (by decide +kernel : ∀ a b c : Fin 2,
    (orderNormForm ((a.val : ℚ) / 2) ((b.val : ℚ) / 2) ((c.val : ℚ) / 2)).den = 1 →
      a = 0 ∧ b = 0 ∧ c = 0) a b c h

theorem trace_eleven_residue (a b c u w : ℤ)
    (hu : 3 * a + 2 * b + 4 * c = 11 * u) (hw : 4 * a + 2 * b = 11 * w) :
    ∃ A B : ℤ, a = 11 * A + 4 * c ∧ b = 11 * B + 3 * c := by
  refine ⟨w - u, 6 * (w - 4 * (w - u) - 2 * c) - (b - 3 * c), ?_, ?_⟩ <;> omega

theorem eleven_dvd_of_norm_int (r k : ℤ) (h : (k : ℚ) = 2 * (r : ℚ) ^ 3 / 11) :
    (11 : ℤ) ∣ r := by
  have hp : Prime (11 : ℤ) := Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 11)
  have hmul : (11 : ℤ) ∣ 2 * r ^ 3 := by
    refine ⟨k, ?_⟩
    have hRat : 2 * (r : ℚ) ^ 3 = 11 * (k : ℚ) := by
      calc
        _ = (k : ℚ) * 11 := ((eq_div_iff (by norm_num : (11 : ℚ) ≠ 0)).mp h).symm
        _ = _ := mul_comm _ _
    exact_mod_cast hRat
  exact hp.dvd_of_dvd_pow ((hp.dvd_or_dvd hmul).resolve_left (by decide))

#print axioms parity_split
#print axioms half_norm_den_eq_one
#print axioms trace_eleven_residue
#print axioms eleven_dvd_of_norm_int

end BSD.ElevenA1
