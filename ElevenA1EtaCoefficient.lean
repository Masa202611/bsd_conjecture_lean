module

public import Mathlib.RingTheory.PowerSeries.Basic

/-! Stabilization of the formal coefficient at the bad prime of 11a1. -/

@[expose] public section

namespace BSD.ElevenA1

open PowerSeries

variable {R : Type*} [CommRing R]

/-- One step of the integer coefficient calculation for a factor 1 - X^k. -/
def etaStep (k : ℕ) (f : ℕ → ℤ) (d : ℕ) : ℤ :=
  f d - if k ≤ d then f (d-k) else 0

def etaTable : ℕ → ℕ → ℤ
  | 0 => fun d => if d = 0 then 1 else 0
  | n+1 => etaStep (n+1) (etaStep (n+1) (etaTable n))

noncomputable def etaBlock (r n : ℕ) : PowerSeries R :=
  ∏ i ∈ Finset.range n, (1 - X ^ (r * (i+1))) ^ 2

private theorem step_sound (p : PowerSeries R) (f : ℕ → ℤ)
    (h : ∀ d, coeff d p = (f d : R)) (k d : ℕ) :
    coeff d (p * (1 - X ^ k)) = (etaStep k f d : R) := by
  rw [mul_sub, mul_one, map_sub, coeff_mul_X_pow', h, h]
  simp [etaStep, apply_ite Int.cast]

theorem etaTable_sound (n d : ℕ) :
    coeff d (etaBlock 1 n : PowerSeries R) = (etaTable n d : R) := by
  induction n generalizing d with
  | zero => simp [etaBlock, coeff_one, etaTable, apply_ite Int.cast]
  | succ n ih =>
    unfold etaBlock
    rw [Finset.prod_range_succ, one_mul, sq, ← mul_assoc]
    exact step_sound _ _ (step_sound _ _ ih (n+1)) (n+1) d

/-- All factors of degree greater than the queried degree can be dropped. -/
theorem coeff_mul_etaBlock_stable (p : PowerSeries R) (r d m n : ℕ)
    (hm : d < r * (m+1)) (hn : m ≤ n) :
    coeff d (p * etaBlock r n) = coeff d (p * etaBlock r m) := by
  induction n, hn using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    have hk := hm.trans_le (Nat.mul_le_mul_left r (Nat.succ_le_succ hn))
    have drop (q : PowerSeries R) :
        coeff d (q * (1 - X ^ (r * (n+1)))) = coeff d q := by
      rw [mul_sub, mul_one, map_sub, coeff_mul_X_pow', ite_eq_right (not_le.mpr hk), sub_zero]
    unfold etaBlock at *
    rw [Finset.prod_range_succ, ← mul_assoc, sq, ← mul_assoc, drop, drop, ih]

/-- Independent cutoffs for the two blocks of the formal eta product. -/
theorem eta_coeff_eleven (n m : ℕ) (hn : 10 ≤ n) :
    coeff 11 ((etaBlock 1 n : PowerSeries R) * etaBlock 11 m * X) = 1 := by
  have calc10 : etaTable 10 10 = 1 := by decide +kernel
  rw [← pow_one (X : PowerSeries R), coeff_mul_X_pow' _ 1 11, ite_eq_left (by decide)]
  change coeff 10 _ = _
  rw [coeff_mul_etaBlock_stable _ 11 10 0 m (by decide) (Nat.zero_le m)]
  have h0 : (etaBlock 11 0 : PowerSeries R) = 1 := by simp [etaBlock]
  rw [h0, mul_one, ← one_mul (etaBlock 1 n : PowerSeries R),
    coeff_mul_etaBlock_stable _ 1 10 10 n (by decide) hn, one_mul, etaTable_sound, calc10,
    Int.cast_one]

/-- Define the formal product by its diagonal truncations. -/
noncomputable def formalEtaEleven : PowerSeries R :=
  PowerSeries.mk fun d => coeff d ((etaBlock 1 d : PowerSeries R) * etaBlock 11 d * X)

/-- Each coefficient is independent of both sufficiently large cutoffs. -/
theorem formalEtaEleven_stable (d n m : ℕ) (hn : d ≤ n) (hm : d ≤ m) :
    coeff d (formalEtaEleven : PowerSeries R) =
      coeff d ((etaBlock 1 n : PowerSeries R) * etaBlock 11 m * X) := by
  rw [formalEtaEleven, coeff_mk, mul_right_comm, mul_right_comm (etaBlock 1 n) _ X,
    coeff_mul_etaBlock_stable _ 11 d d m (by omega) hm,
    mul_comm (etaBlock 1 d) X, mul_comm (etaBlock 1 n) X,
    mul_right_comm X, mul_right_comm X (etaBlock 1 n),
    coeff_mul_etaBlock_stable _ 1 d d n (by omega) hn]

theorem formalEtaEleven_coeff_eleven :
    coeff 11 (formalEtaEleven : PowerSeries R) = 1 := by
  rw [formalEtaEleven, coeff_mk, eta_coeff_eleven _ _ (by decide)]

#print axioms formalEtaEleven_stable
#print axioms formalEtaEleven_coeff_eleven
#print axioms etaTable_sound
#print axioms coeff_mul_etaBlock_stable
#print axioms eta_coeff_eleven

end BSD.ElevenA1
