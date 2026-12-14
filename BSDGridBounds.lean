module

public import BSDGridRegular
public import BSDGridAnyOrder
public import BSDScaleApproximation

/-! From finite synthesis to the weighted approximation test. -/

@[expose] public section
namespace BSD.Grid

open MeasureTheory UpperHalfPlane Complex Set Scale

variable {Γ : Subgroup (GL (Fin 2) ℝ)} {k : ℤ} {f : CuspForm Γ k}
  {j r : ℕ} {ε u : ℝ}

theorem weighted_integrable {a : ℝ → ℂ} (ha : a ∈ cells) (j : ℕ) :
    IntegrableOn (weighted a j) (Ioi 0) := by
  have h : weighted a j ∈ cells := by
    obtain ⟨hc, ht, hz⟩ := ha
    refine ⟨(Real.continuousOn_log.mono (fun x hx => ne_of_gt hx) |>.pow j).smul hc,
      ?_, ?_⟩
    · filter_upwards [ht] with t he
      simp [weighted, he]
    · filter_upwards [hz] with t he
      simp [weighted, he]
  simpa [MellinConvergent] using (admissible h).1 1

theorem of_difference {a g : ℝ → ℂ} (hu : u ≠ 0)
    (ha : a ∈ cells) (hg : g ∈ cells) (he : (Scale.diff u)^[r] g = a)
    (hf : IntegrableOn (weighted (fun t => f (ofComplex (I*t))) j) (Ioi 0))
    (hb : (∫ t in Ioi (0 : ℝ), ‖weighted (fun x => f (ofComplex (I*x))) j t -
      weighted a j t‖) ≤ ε) : Approx f r j ε a := by
  have hz (n : ℕ) : (Scale.diff 1)^[n] (0 : ℝ → ℂ) = 0 := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih]
      funext t
      simp [Scale.diff]
  obtain ⟨hl, ht, h0⟩ := rapid ha
  have hi := weighted_integrable ha j
  refine ⟨hl, ht, h0, hi, hf.sub hi, hb, u, 1, g, 0, hu, one_ne_zero,
    (admissible hg).1, (admissible cells.zero_mem).1,
    (admissible hg).2, (admissible cells.zero_mem).2, ?_⟩
  simp [hz, he]

theorem corrected_approx {b : ℝ → ℂ} (hu : u ≠ 0) (hc : b ∈ cells)
    {m : ℕ} (hm : m ≠ 0) (s : Finset ℕ) (w : ℕ → ℂ)
    (hf : IntegrableOn (weighted (fun t => f (ofComplex (I*t))) j) (Ioi 0))
    (hb : (∫ t in Ioi (0 : ℝ), ‖weighted (fun x => f (ofComplex (I*x))) j t -
      weighted (corrected (atom u b) m s w) j t‖) ≤ ε) :
    Approx f 4 j ε (corrected (atom u b) m s w) :=
  of_difference hu (corrected_mem cells (atom_mem hc u) m s w)
    (source_mem cells (atom_mem hc u) m s w) (fourth_difference u b hm s w) hf hb

#print axioms weighted_integrable
#print axioms of_difference
#print axioms corrected_approx

end BSD.Grid
