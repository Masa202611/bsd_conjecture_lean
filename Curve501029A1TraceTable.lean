module

public import BSDEquiJoin
public import Curve501029A1Counts
public import BSDPrimeCap
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The packed integer computation counts affine points of the same
Weierstrass model that occurs in the exact-level hypothesis. -/

@[expose] public section
namespace BSD.Curve501029A1
open Finset Horner PrimeCap UpperHalfPlane

private theorem collect_range (f : ℕ → ℕ) (n : ℕ) :
    collect f n = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [collect]
  | succ n ih =>
    rw [sum_range_succ, ← ih]
    rfl

private theorem collect_zmod (p : ℕ) [NeZero p] (f : ℕ → ℕ) :
    collect f p = ∑ x : ZMod p, f x.val := by
  let e : Fin p ≃ ZMod p :=
    ⟨fun i => (i.val : ZMod p), fun x => ⟨x.val, x.val_lt⟩,
     fun i => Fin.ext (ZMod.val_natCast_of_lt i.isLt), fun x => ZMod.natCast_zmod_val x⟩
  rw [collect_range, ← Fin.sum_univ_eq_sum_range, ← e.sum_comp (fun x => f x.val)]
  refine sum_congr rfl fun i _ => ?_
  exact congrArg f (ZMod.val_natCast_of_lt i.isLt).symm

private theorem key_match (p : ℕ) [NeZero p] (x y : ZMod p) :
    keyX p x.val = keyY p y.val ↔
    y^2 + y = x^3 + x^2 + ((-72 : ℤ) : ZMod p) * x + ((210 : ℤ) : ZMod p) := by
  have h72 : ((72 % p : ℕ) : ZMod p) = (72 : ZMod p) := by
    rw [← ZMod.val_natCast, ZMod.natCast_zmod_val]
    norm_num
  have hx : keyX p x.val = (x^3 + x^2 + ((-72 : ℤ) : ZMod p)*x + ((210 : ℤ) : ZMod p)).val := by
    unfold keyX
    rw [← ZMod.val_natCast]
    congr 1
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
      Nat.cast_sub (Nat.mod_lt _ (NeZero.pos p)).le, ZMod.natCast_self, h72,
      ZMod.natCast_zmod_val]
    push_cast
    ring
  have hy : keyY p y.val = (y^2 + y).val := by
    unfold keyY
    rw [← ZMod.val_natCast, Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val, pow_two]
  rw [hx, hy]
  exact ⟨fun h => (ZMod.val_injective p h).symm, fun h => congrArg ZMod.val h.symm⟩

theorem count_affine (p : ℕ) [NeZero p] (hle : p ≤ 881) :
    count p = affineCount p (-72) 210 := by
  have hb : Fintype.card (ZMod p) * Fintype.card (ZMod p) < 1048576 := by
    rw [ZMod.card]
    exact (Nat.mul_le_mul hle hle).trans_lt (by decide)
  have hv (y : ZMod p) : keyY p y.val ≤ p-1 :=
    Nat.le_sub_one_of_lt (Nat.mod_lt _ (NeZero.pos p))
  unfold count
  dsimp only
  rw [collect_zmod, collect_zmod, EquiJoin.count_matches
    (fun x : ZMod p => keyX p x.val) (fun y : ZMod p => keyY p y.val) _ _ hb hv]
  exact Fintype.card_congr (Equiv.subtypeEquivRight fun xy => key_match p xy.1 xy.2)

theorem trace_table (q : ℕ) (hq : q.Prime) (hle : q ≤ 881) :
    traceAt (model ℤ) q = (traceTable q : ℂ) := by
  let _ : Fact q.Prime := ⟨hq⟩
  have ne : ((model ℤ).map (Int.castRingHom (ZMod q))).Δ ≠ 0 := by
    rw [WeierstrassCurve.map_Δ, discriminant, Int.coe_castRingHom]
    intro hh
    have hd : q ∣ 501029 := by exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp hh
    have he := (Nat.prime_dvd_prime_iff_eq hq prime501029).mp hd
    omega
  unfold traceTable
  rw [← table_counts q hq hle, count_affine q hle]
  push_cast
  exact trace_from_count (-72) 210 q ne

def lowerColumn := prefixList (fun n => (columns 881 traceTable n).1) 5000
def negativeColumn := prefixList (fun n => (columns 881 traceTable n).2) 5000

theorem table_reduction (h : ExactLevelData (model ℤ))
    (sc : Scores lowerColumn negativeColumn) :
    ∃ f : Form, GoodHecke 501029 (fun n => (qExpansion 1 f).coeff n) ∧
      TraceAgreement (model ℤ) f ∧
      let L := ModularForm.L (by decide : (0 : ℤ) < 2) f
      analyticOrderAt L 1 ≤ 4 ∧
      (analyticOrderAt L 1 = 4 ↔ L 1 = 0 ∧ iteratedDeriv 2 L 1 = 0) :=
  cap_reduction h 881 (by decide) (by decide) traceTable trace_table sc

#print axioms count_affine
#print axioms trace_table
#print axioms table_reduction
end BSD.Curve501029A1
