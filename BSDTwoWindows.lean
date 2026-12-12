module

public import BSDFrickeFiniteSigns
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith

/-! Two short monotonicity windows suffice. No monotonicity is needed
in the three regions where the sign is already certified. -/

@[expose] public section
namespace BSD

open Set Filter Asymptotics

structure TwoWindows (Q : ℝ → ℝ) (a b d e R : ℝ) : Prop where
  left : 0 < a
  first : a < b
  gap : b < d
  second : d < e
  right : e < R
  cont : ContinuousOn Q (Icc 0 R)
  early : ∀ x ∈ Icc 0 a, 0 < Q x
  down : StrictAntiOn Q (Icc a b)
  middle : ∀ x ∈ Icc b d, Q x < 0
  up : StrictMonoOn Q (Icc d e)
  late : ∀ x ∈ Icc e R, 0 < Q x

theorem TwoWindows.crossings {Q : ℝ → ℝ} {a b d e R : ℝ} (h : TwoWindows Q a b d e R) :
    ∃ u ∈ Ioo a b, ∃ v ∈ Ioo d e, Q u = 0 ∧ Q v = 0 ∧
      (∀ x ∈ Ico 0 u, 0 < Q x) ∧ (∀ x ∈ Ioo u v, Q x < 0) ∧
      (∀ x ∈ Ioc v R, 0 < Q x) := by
  have ha := h.left
  have hab := h.first
  have hbd := h.gap
  have hde := h.second
  have he := h.right
  have qa := h.early a ⟨ha.le,le_rfl⟩
  have qb := h.middle b ⟨le_rfl,hbd.le⟩
  have qd := h.middle d ⟨hbd.le,le_rfl⟩
  have qe := h.late e ⟨le_rfl,he.le⟩
  obtain ⟨u,hu,zu⟩ := intermediate_value_Icc' hab.le
    (h.cont.mono (Icc_subset_Icc ha.le (by linarith))) (show 0 ∈ Icc (Q b) (Q a) from ⟨qb.le,qa.le⟩)
  obtain ⟨v,hv,zv⟩ := intermediate_value_Icc hde.le
    (h.cont.mono (Icc_subset_Icc (by linarith) he.le)) (show 0 ∈ Icc (Q d) (Q e) from ⟨qd.le,qe.le⟩)
  have au := lt_of_le_of_ne hu.1 (fun h => qa.ne' (h.symm ▸ zu))
  have ub := lt_of_le_of_ne hu.2 (fun h => qb.ne (h ▸ zu))
  have dv := lt_of_le_of_ne hv.1 (fun h => qd.ne (h.symm ▸ zv))
  have ve := lt_of_le_of_ne hv.2 (fun h => qe.ne' (h ▸ zv))
  refine ⟨u,⟨au,ub⟩,v,⟨dv,ve⟩,zu,zv,?_,?_,?_⟩
  · intro x hx
    rcases le_total x a with hxa | hax
    · exact h.early x ⟨hx.1,hxa⟩
    exact zu ▸ h.down ⟨hax,(hx.2.trans ub).le⟩ hu hx.2
  · intro x hx
    rcases le_total x b with hxb | hbx
    · exact zu ▸ h.down hu ⟨(au.trans hx.1).le,hxb⟩ hx.1
    rcases le_total x d with hxd | hdx
    · exact h.middle x ⟨hbx,hxd⟩
    exact zv ▸ h.up ⟨hdx,(hx.2.trans ve).le⟩ hv hx.2
  · intro x hx
    rcases le_total x e with hxe | hex
    · exact zv ▸ h.up hv ⟨(dv.trans hx.1).le,hxe⟩ hx.1
    exact h.late x ⟨hex,hx.2⟩

theorem mellin_order_le_four_of_two_cuts {w : ℝ → ℝ} {N c u v : ℝ}
    (hN : 0 < N) (hc : 0 < c) (fix : 1/(N*c) = c) (hu : c < u) (hv : u < v)
    (hCont : ContinuousOn w (Ioi 0))
    (hTop : ∀ r : ℝ, (fun t => (w t : ℂ)) =O[atTop] (fun t => t ^ (-r)))
    (hFr : ∀ t : ℝ, 0 < t → w (1/(N*t)) = (N*t^2) * w t)
    (hL : ∀ t ∈ Ico c u, 0 < w t) (hM : ∀ t ∈ Ioo u v, w t < 0)
    (hR : ∀ t ∈ Ioi v, 0 < w t) :
    analyticOrderAt (mellin (fun t => (w t : ℂ))) 1 ≤ 4 := by
  have hs (x : ℝ) (hx : x ∈ ({u,v} : Finset ℝ)) : c < x := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hu
    · exact hu.trans hv
  have sign (t : ℝ) (ht : c ≤ t) (hn : t ∉ ({u,v} : Finset ℝ)) :
      0 ≤ cutSign {u,v} t * w t := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    rcases lt_or_gt_of_ne hn.1 with tu | ut
    · simpa [cutSign, Finset.filter_insert, Finset.filter_singleton, tu, tu.trans hv, hv.ne] using (hL t ⟨ht,tu⟩).le
    rcases lt_or_gt_of_ne hn.2 with tv | vt
    · simpa [cutSign, Finset.filter_insert, Finset.filter_singleton, ut.not_gt, tv] using (hM t ⟨ut,tv⟩).le
    · simpa [cutSign, Finset.filter_insert, Finset.filter_singleton, ut.not_gt, vt.not_gt] using (hR t vt).le
  have witness : ∃ t : ℝ, c < t ∧ t ∉ ({u,v} : Finset ℝ) ∧ w t ≠ 0 := by
    obtain ⟨t,ht⟩ := exists_gt v
    exact ⟨t,hu.trans (hv.trans ht),by simp [ht.ne', (hv.trans ht).ne'],(hR t ht).ne'⟩
  have h := mellin_order_le_of_fricke_cuts hN hc fix false {u,v} hs hCont hTop
    (by simpa using hFr) sign witness
  norm_num [hv.ne] at h
  exact h

#print axioms TwoWindows.crossings
#print axioms mellin_order_le_four_of_two_cuts

end BSD
