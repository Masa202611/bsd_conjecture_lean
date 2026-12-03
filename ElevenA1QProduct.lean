module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Positivity of the real q-product for 11a1

For 0 ≤ q < 1, the partial products of ∏ (1 - qⁿ) decrease to a strictly
positive infimum. A bound for every finite tail prevents the limit from
being zero. This supplies the real product positivity used in the
weight-two newform of level 11, expressed here in its real q-variable.
-/

@[expose] public section

namespace BSD.ElevenA1

open scoped BigOperators

/-- The factors with exponents offset + 1 through offset + terms. -/
def partialQProduct {R : Type*} [CommRing R] (q : R) (offset terms : ℕ) : R :=
  ∏ i ∈ Finset.range terms, (1 - q ^ (offset + i + 1))

section OrderedRing

variable {R : Type*} [CommRing R]

theorem partialQProduct_add (q : R) (offset m n : ℕ) :
    partialQProduct q offset (m + n) =
      partialQProduct q offset m * partialQProduct q (offset + m) n := by
  simp [partialQProduct, Finset.prod_range_add, Nat.add_assoc]

private theorem partialQProduct_succ_first (q : R) (offset n : ℕ) :
    partialQProduct q offset (n + 1) =
      (1 - q ^ (offset + 1)) * partialQProduct q (offset + 1) n := by
  simp [partialQProduct, Finset.prod_range_succ', Nat.add_assoc, Nat.add_comm,
    Nat.add_left_comm, mul_comm]

variable [LinearOrder R] [IsStrictOrderedRing R]

theorem partialQProduct_pos {q : R} (hq₀ : 0 ≤ q) (hq₁ : q < 1) (offset terms : ℕ) :
    0 < partialQProduct q offset terms := by
  exact Finset.prod_pos fun i _ =>
    sub_pos.mpr (pow_lt_one₀ hq₀ hq₁ (Nat.succ_ne_zero (offset + i)))

theorem partialQProduct_antitone {q : R} (hq₀ : 0 ≤ q) (hq₁ : q < 1) (offset : ℕ) :
    Antitone (partialQProduct q offset) := by
  apply antitone_nat_of_succ_le
  intro n
  calc
    partialQProduct q offset (n + 1) =
        partialQProduct q offset n * (1 - q ^ (offset + n + 1)) := by
      simp [partialQProduct, Finset.prod_range_succ]
    _ ≤ partialQProduct q offset n :=
      mul_le_of_le_one_right (partialQProduct_pos hq₀ hq₁ offset n).le
        (sub_le_self _ (pow_nonneg hq₀ _))

/-- A uniform lower bound for every finite tail, with no division. -/
theorem partialQProduct_tail_bound {q : R} (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1)
    (offset terms : ℕ) :
    1 - q - q ^ (offset + 1) ≤ (1 - q) * partialQProduct q offset terms := by
  induction terms generalizing offset with
  | zero =>
    simpa [partialQProduct] using sub_le_self (1 - q) (pow_nonneg hq₀ (offset + 1))
  | succ n ih =>
    rw [partialQProduct_succ_first]
    let a := q ^ (offset + 1)
    have ih' := ih (offset + 1)
    rw [pow_succ] at ih'
    have ha : a ≤ 1 := pow_le_one₀ hq₀ hq₁
    calc
      1 - q - a ≤ (1 - q - a) + a ^ 2 * q :=
        le_add_of_nonneg_right (mul_nonneg (sq_nonneg a) hq₀)
      _ = (1 - a) * (1 - q - a * q) := by ring
      _ ≤ (1 - a) * ((1 - q) * partialQProduct q (offset + 1) n) :=
        mul_le_mul_of_nonneg_left ih' (sub_nonneg.mpr ha)
      _ = (1 - q) * ((1 - a) * partialQProduct q (offset + 1) n) := by ring

end OrderedRing

/-- The real product is the infimum of its decreasing sequence of partial products. -/
noncomputable def realQProduct (q : ℝ) : ℝ :=
  sInf (Set.range (partialQProduct q 0))

theorem realQProduct_isGLB_prefixes {q : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q < 1) :
    IsGLB (Set.range (partialQProduct q 0)) (realQProduct q) := by
  refine isGLB_csInf (Set.range_nonempty _) ?_
  refine ⟨0, ?_⟩
  rintro _ ⟨n, rfl⟩
  exact (partialQProduct_pos hq₀ hq₁ 0 n).le

/-- Taking all finite sets of factors gives the same greatest lower bound as the prefixes. -/
theorem realQProduct_isGLB_finsets {q : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q < 1) :
    IsGLB (Set.range fun s : Finset ℕ => ∏ i ∈ s, (1 - q ^ (i + 1))) (realQProduct q) := by
  have hglb := realQProduct_isGLB_prefixes hq₀ hq₁
  constructor
  · rintro _ ⟨s, rfl⟩
    obtain ⟨n, hn⟩ := Finset.exists_nat_subset_range s
    refine (hglb.1 ⟨n, rfl⟩).trans ?_
    simpa [partialQProduct] using
      (Finset.prod_anti_set_of_le_one₀
        (f := fun i : ℕ => 1 - q ^ (i + 1))
        (fun _ => sub_nonneg.mpr (pow_le_one₀ hq₀ hq₁.le))
        (fun _ => sub_le_self _ (pow_nonneg hq₀ _)) hn)
  · intro a ha
    apply hglb.2
    rintro _ ⟨n, rfl⟩
    exact ha ⟨Finset.range n, by simp [partialQProduct]⟩

/-- Every sufficiently long tail retains at least half its unit value. -/
theorem half_le_partialQProduct {q : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q < 1)
    {offset : ℕ} (hoffset : q ^ (offset + 1) ≤ (1 - q) / 2) (terms : ℕ) :
    1 / 2 ≤ partialQProduct q offset terms := by
  apply (mul_le_mul_iff_right₀ (sub_pos.mpr hq₁)).mp
  calc
    (1 - q) * (1 / 2) ≤ 1 - q - q ^ (offset + 1) := by linarith
    _ ≤ (1 - q) * partialQProduct q offset terms :=
      partialQProduct_tail_bound hq₀ hq₁.le offset terms

/-- A finite prefix and a cutoff satisfying the geometric bound give a lower bound on the limit. -/
theorem partialQProduct_half_le_realQProduct {q : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q < 1)
    {k : ℕ} (hk : q ^ (k + 1) ≤ (1 - q) / 2) :
    partialQProduct q 0 k / 2 ≤ realQProduct q := by
  unfold realQProduct
  apply le_csInf (Set.range_nonempty _)
  rintro _ ⟨m, rfl⟩
  rcases le_total m k with hmk | hkm
  · exact le_trans (half_le_self_iff.mpr (partialQProduct_pos hq₀ hq₁ 0 k).le)
      (partialQProduct_antitone hq₀ hq₁ 0 hmk)
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hkm
    rw [partialQProduct_add, zero_add, div_eq_mul_inv]
    have htail : (2 : ℝ)⁻¹ ≤ partialQProduct q k n := by
      simpa only [one_div] using half_le_partialQProduct hq₀ hq₁ hk n
    exact mul_le_mul_of_nonneg_left htail (partialQProduct_pos hq₀ hq₁ 0 k).le

theorem realQProduct_pos {q : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q < 1) : 0 < realQProduct q := by
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (half_pos (sub_pos.mpr hq₁)) hq₁
  have hk' : q ^ (k + 1) ≤ (1 - q) / 2 := calc
    q ^ (k + 1) = q ^ k * q := pow_succ _ _
    _ ≤ q ^ k := mul_le_of_le_one_right (pow_nonneg hq₀ _) hq₁.le
    _ ≤ (1 - q) / 2 := hk.le
  exact (half_pos (partialQProduct_pos hq₀ hq₁ 0 k)).trans_le
    (partialQProduct_half_le_realQProduct hq₀ hq₁ hk')

/-- The partial products converge to the infimum from above. -/
theorem realQProduct_approx {q ε : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q < 1) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N,
      realQProduct q ≤ partialQProduct q 0 n ∧
        partialQProduct q 0 n < realQProduct q + ε := by
  have hlt : sInf (Set.range (partialQProduct q 0)) < realQProduct q + ε :=
    lt_add_of_pos_right _ hε
  obtain ⟨_, ⟨N, rfl⟩, hN⟩ :=
    exists_lt_of_csInf_lt (Set.range_nonempty _) hlt
  exact ⟨N, fun n hn => ⟨(realQProduct_isGLB_prefixes hq₀ hq₁).1 ⟨n, rfl⟩,
    (partialQProduct_antitone hq₀ hq₁ 0 hn).trans_lt hN⟩⟩

/-- The real q-variable expression for the normalized level-11 newform. -/
noncomputable def levelElevenQProduct (q : ℝ) : ℝ :=
  q * (realQProduct q) ^ 2 * (realQProduct (q ^ 11)) ^ 2

theorem levelElevenQProduct_pos {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1) :
    0 < levelElevenQProduct q := by
  exact mul_pos (mul_pos hq₀ (pow_pos (realQProduct_pos hq₀.le hq₁) _))
    (pow_pos (realQProduct_pos (pow_nonneg hq₀.le _) (pow_lt_one₀ hq₀.le hq₁ (by decide))) _)

#print axioms partialQProduct_tail_bound
#print axioms realQProduct_pos
#print axioms realQProduct_isGLB_finsets
#print axioms realQProduct_approx
#print axioms levelElevenQProduct_pos

end BSD.ElevenA1
