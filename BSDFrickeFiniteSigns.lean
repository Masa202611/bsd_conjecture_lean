module

public import BSDReflectedCuts
public import BSDMellinSignChanges
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! A half-axis sign certificate for either Fricke sign, at arbitrary finite depth. -/

@[expose] public section
namespace BSD

open Filter Set Asymptotics
open scoped Topology

/-- Absolute values transfer rapid decay even when the root number is negative. -/
theorem decay_of_signed_fricke {w : ℝ → ℝ} {N ε : ℝ} (hN : 0 < N) (he : |ε| = 1)
    (hTop : ∀ r : ℝ, (fun t => (w t : ℂ)) =O[atTop] (fun t => t ^ (-r)))
    (hFr : ∀ t : ℝ, 0 < t → w (1 / (N*t)) = ε * (N*t^2) * w t) (r : ℝ) :
    (fun t => (w t : ℂ)) =O[𝓝[>] 0] (fun t => t ^ (-r)) := by
  have ha (a : ℝ) : (fun t => (↑|w t| : ℂ)) =O[atTop] (fun t => t ^ (-a)) := by
    simpa [isBigO_iff] using hTop a
  have hf (t : ℝ) (ht : 0 < t) : |w (1/(N*t))| = (N*t^2) * |w t| := by
    rw [hFr t ht, abs_mul, abs_mul, he, one_mul, abs_of_pos (mul_pos hN (pow_pos ht 2))]
  simpa [isBigO_iff] using isBigO_nhdsGT_zero_of_fricke (w := fun t => |w t|) hN ha hf r

/-- Only the cuts above the fixed point are supplied. The Boolean records
whether reflection changes sign. A nonzero sample can be in any open chamber. -/
theorem mellin_order_le_of_fricke_cuts {w : ℝ → ℝ} {N c : ℝ}
    (hN : 0 < N) (hc : 0 < c) (fix : 1/(N*c) = c)
    (odd : Bool) (s : Finset ℝ) (hs : ∀ x ∈ s, c < x)
    (hCont : ContinuousOn w (Ioi 0))
    (hTop : ∀ r : ℝ, (fun t => (w t : ℂ)) =O[atTop] (fun t => t ^ (-r)))
    (hFr : ∀ t : ℝ, 0 < t → w (1/(N*t)) = (if odd then -1 else 1) * (N*t^2) * w t)
    (hSign : ∀ t : ℝ, c ≤ t → t ∉ s → 0 ≤ cutSign s t * w t)
    (hW : ∃ t : ℝ, c < t ∧ t ∉ s ∧ w t ≠ 0) :
    analyticOrderAt (mellin (fun t => (w t : ℂ))) 1 ≤
      ((2*s.card + (if odd then 1 else 0) : ℕ) : ℕ∞) := by
  let F := fun x : ℝ => 1/(N*x)
  have pos (x : ℝ) (hx : 0 < x) : 0 < F x := one_div_pos.mpr (mul_pos hN hx)
  have inv (x : ℝ) (hx : 0 < x) : F (F x) = x := by
    unfold F
    field_simp
  have anti (x y : ℝ) (hx : 0 < x) (h : x < y) : F y < F x :=
    one_div_lt_one_div_of_lt (mul_pos hN hx) (mul_lt_mul_of_pos_left h hN)
  obtain ⟨u, hu, hp, hstable, hcut, hmem, hsub⟩ :=
    reflected_cuts (F := F) hc fix pos inv anti s hs odd
  have hpow : (-1 : ℝ)^u.card = (if odd then -1 else 1) := by
    rw [hu, pow_add, pow_mul]
    cases odd <;> simp
  have hpos (t : ℝ) (ht : c ≤ t) (hn : t ∉ u) : 0 ≤ cutSign u t * w t := by
    rw [hcut t ht]
    exact hSign t ht (fun h => hn (hsub h))
  rw [← hu]
  refine analyticOrderAt_mellin_one_le_of_finite_signs u hp hCont hTop
    (decay_of_signed_fricke hN (ε := if odd then -1 else 1) (by split <;> norm_num) hTop hFr) ?_ ?_
  · intro t ht hn
    rcases le_or_gt c t with h | h
    · exact hpos t h hn
    have hft : c < F t := (show F c = c from fix) ▸ anti t c ht h
    have hfn : F t ∉ u := by
      intro h'
      have hh := hstable _ h'
      rw [inv t ht] at hh
      exact hn hh
    have he : cutSign u (F t) * w (F t) = (N*t^2) * (cutSign u t * w t) := by
      rw [cutSign_reflect pos inv anti u hp hstable ht hn, hpow,
        show w (F t) = _ from hFr t ht]
      split <;> ring
    have hh := hpos _ hft.le hfn
    rw [he] at hh
    exact (mul_nonneg_iff_of_pos_left (mul_pos hN (pow_pos ht 2))).mp hh
  · obtain ⟨t,ht,hn,hw⟩ := hW
    exact ⟨t, hc.trans ht, (hmem t ht).not.mpr hn, hw⟩

#print axioms decay_of_signed_fricke
#print axioms mellin_order_le_of_fricke_cuts

end BSD
