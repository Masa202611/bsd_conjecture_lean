module

public import BSDPrimeDetermination
public import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Tactic.IntervalCases

/-! Finite prime tests below a prime level. No recurrence at the level prime is needed. -/

@[expose] public section
namespace BSD

open UpperHalfPlane

def GoodHecke (p : ℕ) (a : ℕ → ℂ) : Prop :=
  a 1 = 1 ∧ (∀ m n : ℕ, m.Coprime n → a (m*n) = a m * a n) ∧
  ∀ q : ℕ, q.Prime → q < p → ∀ j : ℕ,
    a (q^(j+2)) = a q * a (q^(j+1)) - (q : ℂ) * a (q^j)

theorem finite_hecke_coefficients {p B : ℕ} (hB : B < p)
    {a b : ℕ → ℂ} (ha : GoodHecke p a) (hb : GoodHecke p b)
    (agree : ∀ q : ℕ, q.Prime → q ≤ B → a q = b q)
    (n : ℕ) (hn : 0 < n) (hle : n ≤ B) : a n = b n := by
  have hpows (q : ℕ) (hq : q.Prime) (hl : q ≤ B) (j : ℕ) : a (q^j) = b (q^j) := by
    induction j using Nat.twoStepInduction with
    | zero => rw [pow_zero, ha.1, hb.1]
    | one => rw [pow_one, agree q hq hl]
    | more j h0 h1 =>
      rw [ha.2.2 q hq (hl.trans_lt hB), hb.2.2 q hq (hl.trans_lt hB), h0, h1, agree q hq hl]
  rw [Nat.multiplicative_factorization a ha.2.1 ha.1 hn.ne',
    Nat.multiplicative_factorization b hb.2.1 hb.1 hn.ne']
  apply Finsupp.prod_congr
  intro q hq
  exact hpows q (Nat.prime_of_mem_primeFactors hq)
    ((Nat.le_of_dvd hn (Nat.dvd_of_mem_primeFactors hq)).trans hle) _

theorem prime_hecke_test {p : ℕ} [Fact p.Prime] (hp : 6 ≤ p)
    (f g : CuspForm (gammaLevel p) 2)
    (hf : GoodHecke p (fun n => (qExpansion 1 f).coeff n))
    (hg : GoodHecke p (fun n => (qExpansion 1 g).coeff n))
    (agree : ∀ q : ℕ, q.Prime → q ≤ (p-5)/6 →
      (qExpansion 1 f).coeff q = (qExpansion 1 g).coeff q) : f = g :=
  prime_determination hp f g
    (finite_hecke_coefficients (p := p) (B := (p-5)/6) (by omega) hf hg agree)

theorem level389_prime_list : (Finset.range 65).filter Nat.Prime =
    {2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61} := by decide

theorem prime389 : Nat.Prime 389 := by
  refine Nat.prime_def_le_sqrt.mpr ⟨by decide, ?_⟩
  intro m hm hl
  rw [show Nat.sqrt 389 = 19 from (Nat.eq_sqrt.mpr (by decide)).symm] at hl
  interval_cases m <;> decide

theorem level389_hecke_test (f g : CuspForm (gammaLevel 389) 2)
    (hf : GoodHecke 389 (fun n => (qExpansion 1 f).coeff n))
    (hg : GoodHecke 389 (fun n => (qExpansion 1 g).coeff n))
    (agree : ∀ q ∈ ({2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61} : Finset ℕ),
      (qExpansion 1 f).coeff q = (qExpansion 1 g).coeff q) : f = g := by
  have : Fact (Nat.Prime 389) := ⟨prime389⟩
  apply prime_hecke_test (p := 389) (by decide) f g hf hg
  intro q hq hl
  apply agree
  rw [← level389_prime_list, Finset.mem_filter, Finset.mem_range]
  exact ⟨Nat.lt_succ_of_le hl, hq⟩

#print axioms finite_hecke_coefficients
#print axioms prime_hecke_test
#print axioms level389_prime_list
#print axioms prime389
#print axioms level389_hecke_test

end BSD
