module

public import Curve501029A1Assembly
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.List.Forall2
import Mathlib.Tactic.NormNum

/-! From a short table of prime traces to simultaneous coefficient bounds.
The large-prime branch never reads the missing trace. -/

@[expose] public section
namespace BSD.PrimeCap
open Horner UpperHalfPlane

def localTerm (b : ℕ → ℤ) (q : ℕ) : ℕ → ℤ
  | 0 => 1
  | 1 => b q
  | j+2 => b q * localTerm b q (j+1) - (q : ℤ) * localTerm b q j

def build (b : ℕ → ℤ) (n : ℕ) : ℤ :=
  n.factorization.prod (localTerm b)

def largest (n : ℕ) := n.primeFactors.sup id

/-- The two columns are lower bounds for a coefficient and its negative. -/
def columns (C : ℕ) (b : ℕ → ℤ) (n : ℕ) : ℤ × ℤ :=
  let p := largest n
  if p ≤ C then (build b n, -build b n)
  else
    let r := (p : ℤ) * |build b (n/p)|
    (-r, -r)

theorem exact_of_smooth {C N : ℕ} {a : ℕ → ℂ} {b : ℕ → ℤ} (hc : C < N)
    (ha : GoodHecke N a) (ht : ∀ q : ℕ, q.Prime → q ≤ C → a q = (b q : ℂ))
    {n : ℕ} (hn : 0 < n) (hs : largest n ≤ C) : a n = (build b n : ℂ) := by
  have primePower (q : ℕ) (hq : q.Prime) (hl : q ≤ C) (j : ℕ) :
      a (q^j) = (localTerm b q j : ℂ) := by
    induction j using Nat.twoStepInduction with
    | zero => simp [ha.1, localTerm]
    | one => simp [ht q hq hl, localTerm]
    | more j h0 h1 =>
      rw [ha.2.2 q hq (hl.trans_lt hc), ht q hq hl, h0, h1, localTerm]
      push_cast
      rfl
  rw [Nat.multiplicative_factorization a ha.2.1 ha.1 hn.ne']
  unfold build Finsupp.prod
  rw [Int.cast_prod]
  refine Finset.prod_congr rfl fun q hq => primePower q (Nat.prime_of_mem_primeFactors hq) ?_ _
  exact le_trans (Finset.le_sup (f := id) (show q ∈ n.primeFactors from hq)) hs

theorem split_large {n C : ℕ} (hn : 0 < n) (hb : n ≤ C*C) (h : ¬ largest n ≤ C) :
    (largest n).Prime ∧ largest n ∣ n ∧ 0 < n / largest n ∧
    n / largest n ≤ C ∧ (largest n).Coprime (n / largest n) := by
  have hne : n.primeFactors.Nonempty := by
    by_contra hh
    exact h (by simp [largest, Finset.not_nonempty_iff_eq_empty.mp hh])
  have hm : largest n ∈ n.primeFactors := by
    simpa [largest] using (Finset.sup_mem_of_nonempty (f := id) hne)
  have hp := Nat.prime_of_mem_primeFactors hm
  have hd := Nat.dvd_of_mem_primeFactors hm
  have he := Nat.mul_div_cancel' hd
  have hk : 0 < n / largest n := Nat.div_pos (Nat.le_of_dvd hn hd) hp.pos
  have hle : n / largest n ≤ C := by
    by_contra! hh
    exact (not_lt.mpr hb) ((Nat.mul_lt_mul_of_lt_of_lt (lt_of_not_ge h) hh).trans_eq he)
  exact ⟨hp,hd,hk,hle,hp.coprime_iff_not_dvd.mpr
    (fun hdiv => h ((Nat.le_of_dvd hk hdiv).trans hle))⟩

theorem sandwich {C N : ℕ} {a b : ℕ → ℤ} (hc : C < N)
    (ha : GoodHecke N (fun j => (a j : ℂ)))
    (ht : ∀ q : ℕ, q.Prime → q ≤ C → (a q : ℂ) = (b q : ℂ))
    (hm : ∀ p k : ℕ, p.Prime → p < N → p.Coprime k → |a (p*k)| ≤ (p : ℤ) * |a k|)
    {n : ℕ} (hn : 0 < n) (hb : n ≤ C*C) (hl : n < N) :
    (columns C b n).1 ≤ a n ∧ (columns C b n).2 ≤ -a n := by
  have he {k : ℕ} (hk : 0 < k) (hs : largest k ≤ C) : a k = build b k :=
    Int.cast_injective (α := ℂ) (exact_of_smooth hc ha ht hk hs)
  by_cases hs : largest n ≤ C
  · simp [columns, hs, he hn hs]
  obtain ⟨hp,hd,hk,hle,hco⟩ := split_large hn hb hs
  have hs' : largest (n / largest n) ≤ C := by
    apply Finset.sup_le
    intro q hq
    exact (Nat.le_of_dvd hk (Nat.dvd_of_mem_primeFactors hq)).trans hle
  have hm' := hm _ _ hp ((Nat.le_of_dvd hn hd).trans_lt hl) hco
  rw [Nat.mul_div_cancel' hd, he hk hs'] at hm'
  simp only [columns, ite_eq_right hs]
  exact ⟨(abs_le.mp hm').1, neg_le_neg (abs_le.mp hm').2⟩

#print axioms exact_of_smooth
#print axioms split_large
#print axioms sandwich
theorem compare_prefix {a : ℕ → ℤ} {w : ℕ → ℤ × ℤ} {M : ℕ}
    (h : ∀ n : ℕ, 0 < n → n ≤ M → (w n).1 ≤ a n ∧ (w n).2 ≤ -a n) :
    List.Forall₂ (· ≤ ·) (prefixList (fun n => (w n).1) M) (prefixList a M) ∧
    List.Forall₂ (· ≤ ·) (prefixList (fun n => (w n).2) M) (opposite (prefixList a M)) := by
  simp only [prefixList, opposite, List.map_map, List.forall₂_map_left_iff,
    List.forall₂_map_right_iff, List.forall₂_same, List.mem_range, Function.comp_apply]
  exact ⟨fun j hj => (h (j+1) (Nat.succ_pos _) hj).1,
    fun j hj => (h (j+1) (Nat.succ_pos _) hj).2⟩

#print axioms compare_prefix
end BSD.PrimeCap

namespace BSD.Curve501029A1
open UpperHalfPlane Horner PrimeCap

theorem cap_reduction (h : ExactLevelData (model ℤ)) (C : ℕ)
    (hc : C < 501029) (hM : 5000 ≤ C*C) (b : ℕ → ℤ)
    (ht : ∀ q : ℕ, q.Prime → q ≤ C → traceAt (model ℤ) q = (b q : ℂ))
    (sc : Scores (prefixList (fun n => (columns C b n).1) 5000)
      (prefixList (fun n => (columns C b n).2) 5000)) :
    ∃ f : Form, GoodHecke 501029 (fun n => (qExpansion 1 f).coeff n) ∧
      TraceAgreement (model ℤ) f ∧
      let L := ModularForm.L (by decide : (0 : ℤ) < 2) f
      analyticOrderAt L 1 ≤ 4 ∧
      (analyticOrderAt L 1 = 4 ↔ L 1 = 0 ∧ iteratedDeriv 2 L 1 = 0) := by
  obtain ⟨f,a,hf,tf,ha,_,hs⟩ := finite_reduction h
  have hh : GoodHecke 501029 (fun n => (a n : ℂ)) := by
    rw [← show (fun n => (qExpansion 1 f).coeff n) = (fun n => (a n : ℂ)) from funext ha]
    exact hf
  have tr (q : ℕ) (hq : q.Prime) (hl : q ≤ C) : (a q : ℂ) = (b q : ℂ) :=
    (ha q).symm.trans ((tf q hq (hl.trans_lt hc).ne).trans (ht q hq hl))
  have hm (p k : ℕ) (hp : p.Prime) (hl : p < 501029) (hk : p.Coprime k) :
      |a (p*k)| ≤ (p : ℤ) * |a k| := by
    have ht' := prime_multiple hf tf hp hl hk
    rw [ha, ha, Complex.norm_intCast, Complex.norm_intCast] at ht'
    exact_mod_cast ht'
  have hpair (n : ℕ) (hn : 0 < n) (hn' : n ≤ 5000) :=
    sandwich hc hh tr hm hn (hn'.trans hM) (hn'.trans_lt (by decide : 5000 < 501029))
  obtain ⟨hl,hu⟩ := compare_prefix (w := columns C b) (M := 5000) hpair
  exact ⟨f,hf,tf,hs _ _ sc hl hu⟩

#print axioms cap_reduction
end BSD.Curve501029A1
