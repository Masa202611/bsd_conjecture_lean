module

public import BSDMellinFiniteSigns
import Mathlib.Tactic.FieldSimp

/-! Transport a finite sign partition through an order-reversing involution. -/

@[expose] public section
namespace BSD

open Finset

noncomputable def cutSign (s : Finset ℝ) (t : ℝ) : ℝ :=
  (-1 : ℝ) ^ (s.filter (fun a => t < a)).card

/-- Reflection exchanges cuts strictly to the right of the sample with
the complementary cuts, provided the sample is not itself a cut. -/
theorem cutSign_reflect {F : ℝ → ℝ}
    (pos : ∀ x, 0 < x → 0 < F x)
    (inv : ∀ x, 0 < x → F (F x) = x)
    (anti : ∀ x y, 0 < x → x < y → F y < F x)
    (s : Finset ℝ) (hs : ∀ x ∈ s, 0 < x) (stable : ∀ x ∈ s, F x ∈ s)
    {t : ℝ} (ht : 0 < t) (hts : t ∉ s) :
    cutSign s (F t) = (-1 : ℝ)^s.card * cutSign s t := by
  have hc : (s.filter (fun a => F t < a)).card =
      (s.filter (fun a => ¬ t < a)).card := by
    refine card_bij (fun a _ => F a) ?_ ?_ ?_
    · intro a ha
      obtain ⟨h,h'⟩ := mem_filter.mp ha
      have hl := anti (F t) a (pos t ht) h'
      rw [inv t ht] at hl
      exact mem_filter.mpr ⟨stable a h, not_lt.mpr hl.le⟩
    · intro a ha b hb eq
      have h := congrArg F eq
      rwa [inv a (hs a (mem_filter.mp ha).1), inv b (hs b (mem_filter.mp hb).1)] at h
    · intro b hb
      obtain ⟨h,h'⟩ := mem_filter.mp hb
      have hl : b < t := lt_of_le_of_ne (le_of_not_gt h') (fun eq => hts (eq ▸ h))
      exact ⟨F b, mem_filter.mpr ⟨stable b h, anti b t (hs b h) hl⟩, inv b (hs b h)⟩
  unfold cutSign
  rw [hc]
  let n := (s.filter (fun a => t < a)).card
  let m := (s.filter (fun a => ¬ t < a)).card
  have hnm : n + m = s.card := card_filter_add_card_filter_not (s := s) (fun a => t < a)
  change (-1 : ℝ)^m = (-1 : ℝ)^s.card * (-1 : ℝ)^n
  rw [← hnm, ← pow_add, show n + m + n = 2*n+m by omega, pow_add, pow_mul]
  simp

/-- Positive symmetry pairs every cut. Negative symmetry adds the fixed point. -/
theorem reflected_cuts {F : ℝ → ℝ} {c : ℝ} (hc : 0 < c) (fix : F c = c)
    (pos : ∀ x, 0 < x → 0 < F x)
    (inv : ∀ x, 0 < x → F (F x) = x)
    (anti : ∀ x y, 0 < x → x < y → F y < F x)
    (s : Finset ℝ) (hs : ∀ x ∈ s, c < x) (odd : Bool) :
    ∃ u : Finset ℝ, u.card = 2*s.card + (if odd then 1 else 0) ∧
      (∀ x ∈ u, 0 < x) ∧ (∀ x ∈ u, F x ∈ u) ∧
      (∀ t, c ≤ t → cutSign u t = cutSign s t) ∧
      (∀ t, c < t → (t ∈ u ↔ t ∈ s)) ∧ s ⊆ u := by
  classical
  let v := s ∪ s.image F
  have below (x : ℝ) (h : x ∈ s.image F) : x < c := by
    obtain ⟨a, ha, rfl⟩ := mem_image.mp h
    exact (anti c a hc (hs a ha)).trans_eq fix
  have dis : Disjoint s (s.image F) :=
    disjoint_left.mpr fun a ha hb => (hs a ha).not_ge (below a hb).le
  have hcard : v.card = 2*s.card := by
    have h : Set.InjOn F (↑s : Set ℝ) := by
      intro a ha b hb eq
      have e := congrArg F eq
      rwa [inv a (hc.trans (hs a ha)), inv b (hc.trans (hs b hb))] at e
    rw [show v = s ∪ s.image F from rfl, card_union_of_disjoint dis,
      card_image_of_injOn h, two_mul]
  have hn : c ∉ v := by
    intro h
    rcases mem_union.mp h with h | h
    · exact (hs c h).false
    · exact (below c h).false
  have hp (x : ℝ) (hx : x ∈ v) : 0 < x := by
    rcases mem_union.mp hx with h | h
    · exact hc.trans (hs x h)
    · obtain ⟨a,ha,rfl⟩ := mem_image.mp h
      exact pos a (hc.trans (hs a ha))
  have hst (x : ℝ) (hx : x ∈ v) : F x ∈ v := by
    rcases mem_union.mp hx with h | h
    · exact mem_union_right _ (mem_image_of_mem F h)
    · obtain ⟨a,ha,rfl⟩ := mem_image.mp h
      rw [inv a (hc.trans (hs a ha))]
      exact mem_union_left _ ha
  let u := if odd then insert c v else v
  have sub : s ⊆ u := by
    intro x hx
    have hv : x ∈ v := mem_union_left _ hx
    unfold u
    split
    · exact mem_insert_of_mem hv
    · exact hv
  have hu (x : ℝ) (hx : x ∈ u) : x = c ∨ x ∈ v := by
    unfold u at hx
    split at hx
    · exact mem_insert.mp hx
    · exact Or.inr hx
  have hm (t : ℝ) (ht : c < t) : t ∈ u ↔ t ∈ s := by
    refine ⟨fun h => ?_, fun h => sub h⟩
    have hv := (hu t h).resolve_left ht.ne'
    exact (mem_union.mp hv).resolve_right (fun h' => ht.not_ge (below t h').le)
  refine ⟨u, ?_, ?_, ?_, ?_, hm, sub⟩
  · cases odd <;> simp [u, hn, hcard]
  · intro x hx
    rcases hu x hx with rfl | h
    · exact hc
    · exact hp x h
  · intro x hx
    rcases hu x hx with rfl | h
    · rwa [fix]
    · unfold u
      split
      · exact mem_insert_of_mem (hst x h)
      · exact hst x h
  · intro t ht
    have e : u.filter (fun a => t < a) = s.filter (fun a => t < a) := by
      ext a
      simp only [mem_filter]
      exact ⟨fun h => ⟨(hm a (ht.trans_lt h.2)).mp h.1, h.2⟩, fun h => ⟨sub h.1,h.2⟩⟩
    rw [cutSign, cutSign, e]

#print axioms cutSign_reflect
#print axioms reflected_cuts

end BSD
