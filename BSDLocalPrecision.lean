module

public import BSDObservationMargin
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.NormNum

/-! Exact precision thresholds for observations of one integer coordinate.
A row with loss a measures p^a * x modulo p^k. -/

@[expose] public section

namespace BSD

/-- Count the residues killed by one diagonal entry. -/
def killedCount (k c : ℕ) : ℕ :=
  ((Finset.range k).filter (fun x => k ∣ c * x)).card

def diagonalCount (k a b : ℕ) : ℕ := killedCount k a * killedCount k b

/-- Same determinant and zero reduction modulo five, different kernel
sizes modulo twenty-five. The two coordinates are counted independently. -/
theorem same_mod_p_distinct_kernel :
    5 * 125 = 25 * 25 ∧ (5 % 5, 125 % 5) = (25 % 5, 25 % 5) ∧
    diagonalCount 25 5 125 = 125 ∧ diagonalCount 25 25 25 = 625 := by
  decide +kernel

/-- If no observation has enough effective precision, the last digit
supplies a common collision. This works even for infinitely many rows. -/
theorem precision_collision {ι : Type*} {p : ℕ} (hp : 1 < p)
    (a k : ι → ℕ) (N : ℕ) (h : ∀ i, k i ≤ a i + N) :
    (∀ i, p ^ k i ∣ p ^ a i * p ^ N) ∧ ¬ p ^ (N+1) ∣ p ^ N := by
  constructor
  · intro i
    rw [← pow_add]
    exact pow_dvd_pow p (h i)
  · rw [Nat.pow_dvd_pow_iff_le_right hp]
    omega

/-- A family determines a residue modulo p^(N+1) precisely when one
row reaches that depth after its loss. No primality is needed. -/
theorem precision_iff {ι : Type*} {p : ℕ} (hp : 1 < p)
    (a k : ι → ℕ) (N : ℕ) :
    (∀ x : ℕ, (∀ i, p ^ k i ∣ p ^ a i * x) → p ^ (N+1) ∣ x) ↔
      ∃ i, a i + (N+1) ≤ k i := by
  constructor
  · intro hall
    by_contra h
    have hlow (i : ι) : k i ≤ a i + N := by
      have hi : ¬ a i + (N+1) ≤ k i := fun he => h ⟨i, he⟩
      omega
    obtain ⟨hc, hn⟩ := precision_collision hp a k N hlow
    exact hn (hall _ hc)
  · rintro ⟨i, hi⟩ x hx
    have hd := (pow_dvd_pow p hi).trans (hx i)
    rw [pow_add] at hd
    exact Nat.dvd_of_mul_dvd_mul_left (pow_pos (by omega : 0 < p) _) hd

#print axioms same_mod_p_distinct_kernel
#print axioms precision_collision
#print axioms precision_iff

end BSD
