module

public import BSDFusedHorner
public import Curve501029A1Series
import Mathlib.Tactic.Linarith

/-! Connect a compressed sign test to the existing real polynomial margins.
The prefix, the omitted suffix and their identification are explicit inputs. -/

@[expose] public section
namespace BSD.Curve501029A1

open Horner

def Window (P : ℝ → ℝ) (L R : ℤ) : Prop :=
  ∃ (a b tail : List ℤ) (seed : ℤ), List.Forall₂ (· ≤ ·) a b ∧
    10 < fused L R 1000 10000 seed a ∧
    ∀ x : ℝ, 0 ≤ x → L ≤ x * 1000 → x * 1000 ≤ R →
      (seed : ℝ) ≤ 10000 * value x tail ∧ P x = value x (b ++ tail)

theorem Window.sound {P : ℝ → ℝ} {L R : ℤ} (h : Window P L R)
    {x : ℝ} (hx : 0 ≤ x) (hl : L ≤ x * 1000) (hr : x * 1000 ≤ R) :
    1/1000 < P x := by
  obtain ⟨a,b,t,z,hb,hz,hp⟩ := h
  obtain ⟨ht,he⟩ := hp x hx hl hr
  rw [he]
  exact certified_margin hx hl hr hb t ht hz

theorem nine_windows {P : ℝ → ℝ}
    (a : Window P 0 360) (b : Window P 360 380)
    (c : Window (fun x => -deriv P x) 380 400)
    (d : Window (fun x => -P x) 400 540)
    (e : Window (fun x => -P x) 540 880)
    (f : Window (fun x => -P x) 880 930)
    (g : Window (deriv P) 930 950)
    (h : Window P 950 975) (i : Window P 975 992) : Margins P := by
  constructor <;> rintro x ⟨hl,hr⟩
  · rcases le_total (x*1000) 360 with hx | hx
    · apply a.sound <;> norm_num <;> linarith
    · apply b.sound <;> norm_num <;> linarith
  · have hc := c.sound (x := x) (by linarith) (by norm_num; linarith) (by norm_num; linarith)
    linarith
  · rcases le_total (x*1000) 540 with hx | hx
    · have hd := d.sound (x := x) (by linarith) (by norm_num; linarith) (by norm_num; linarith)
      linarith
    rcases le_total (x*1000) 880 with hy | hy
    · have he := e.sound (x := x) (by linarith) (by norm_num; linarith) (by norm_num; linarith)
      linarith
    have hf := f.sound (x := x) (by linarith) (by norm_num; linarith) (by norm_num; linarith)
    linarith
  · apply g.sound <;> norm_num <;> linarith
  · rcases le_total (x*1000) 975 with hx | hx
    · apply h.sound <;> norm_num <;> linarith
    · apply i.sound <;> norm_num <;> linarith

#print axioms Window.sound
#print axioms nine_windows

end BSD.Curve501029A1
