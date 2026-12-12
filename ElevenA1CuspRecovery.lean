module

public import BSDCuspRecovery
public import BSDEtaLimit
public import ElevenA1RankComparison
public import ElevenA1CoefficientComparison

/-! From cusp samples to the bad Euler coefficient and a conditional rank theorem. -/

@[expose] public section

namespace BSD.ElevenA1

open Filter UpperHalfPlane Complex
open scoped Topology

abbrev levelElevenGroup : Subgroup (GL (Fin 2) ℝ) := CongruenceSubgroup.Gamma0 11

noncomputable def etaTrace (τ : ℍ) : ℂ :=
  ModularForm.eta τ ^ 2 * ModularForm.eta (11 * (τ : ℂ)) ^ 2

variable (f : CuspForm levelElevenGroup 2)
    {ι : Type*} {l : Filter ι} [l.NeBot] {u : ι → ℍ}

private theorem formSum (τ : ℍ) :
    HasSum (fun j => (qExpansion 1 f).coeff j * Function.Periodic.qParam 1 τ ^ j) (f τ) := by
  have hw : (1 : ℝ) ∈ levelElevenGroup.strictPeriods := by
    rw [← CongruenceSubgroup.strictWidthInfty_Gamma0 11]
    exact levelElevenGroup.strictWidthInfty_mem_strictPeriods
  exact ModularForm.hasSum_qExpansion (Γ := levelElevenGroup) f one_pos hw τ

/-- Accuracy through the first bad prime suffices for its coefficient. -/
theorem coeff_eleven_of_cusp_accuracy (hu : Tendsto u l atImInfty)
    (he : Tendsto (fun i => (f (u i) - etaTrace (u i)) /
      Function.Periodic.qParam 1 (u i) ^ 11) l (𝓝 0)) :
    (qExpansion 1 f).coeff 11 = 1 := by
  exact (BSD.cusp_prefix_of_residual one_pos (formSum f)
    (b := fun j => PowerSeries.coeff j (formalEtaEleven : PowerSeries ℂ))
    (g := etaTrace) (fun τ => formalEtaEleven_hasSum τ.im_pos) hu 11 he 11 le_rfl).trans
      formalEtaEleven_coeff_eleven

/-- Exact agreement along any one sequence escaping to the cusp suffices. -/
theorem coefficients_of_cusp_samples (hu : Tendsto u l atImInfty)
    (he : ∀ᶠ i in l, f (u i) = etaTrace (u i)) (n : ℕ) :
    (qExpansion 1 f).coeff n = PowerSeries.coeff n (formalEtaEleven : PowerSeries ℂ) := by
  refine BSD.cusp_prefix_of_residual one_pos (formSum f)
    (b := fun j => PowerSeries.coeff j (formalEtaEleven : PowerSeries ℂ))
    (g := etaTrace) (fun τ => formalEtaEleven_hasSum τ.im_pos) hu n ?_ n le_rfl
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [he] with i hi
  simp [hi]

theorem formalEtaEleven_coeff_one :
    PowerSeries.coeff 1 (formalEtaEleven : PowerSeries ℂ) = 1 := by
  rw [formalEtaEleven, PowerSeries.coeff_mk, ← pow_one (PowerSeries.X : PowerSeries ℂ),
    PowerSeries.coeff_mul_X_pow' _ 1 1, ite_eq_left le_rfl, Nat.sub_self,
    PowerSeries.coeff_zero_eq_constantCoeff_apply]
  simp [etaBlock]

/-- Normalization, the bad-prime initial value and the entire imaginary-axis trace
are derived from the samples. The Hecke and good-prime inputs remain explicit. -/
theorem rank_eq_of_cusp_samples_and_hecke (hu : Tendsto u l atImInfty)
    (he : ∀ᶠ i in l, f (u i) = etaTrace (u i))
    (a : ℕ → ℂ) (ha : ∀ n, a n = (qExpansion 1 f).coeff n)
    (hMul : ∀ m n : ℕ, m.Coprime n → a (m * n) = a m * a n)
    (hPrime : ∀ (p : ℕ) [NeZero p], GoodPrime p → a p = (pointTrace p : ℂ))
    (hGood : ∀ (p : ℕ), GoodPrime p → ∀ j : ℕ,
      a (p ^ (j + 2)) = a p * a (p ^ (j + 1)) - (p : ℂ) * a (p ^ j))
    (hBad : ∀ j : ℕ, a (11 ^ (j + 2)) = a 11 * a (11 ^ (j + 1))) :
    ∃ A : ℂ → ℂ, Differentiable ℂ A ∧
      (∀ s : ℂ, 2 < s.re → A s = (model ℚ).LSeries s) ∧
      analyticOrderAt A 1 = (Module.finrank ℤ RationalPoints : ℕ∞) := by
  have hc := coefficients_of_cusp_samples f hu he
  have hOne : a 1 = 1 := (ha 1).trans ((hc 1).trans formalEtaEleven_coeff_one)
  have h11 : a 11 = 1 := (ha 11).trans ((hc 11).trans formalEtaEleven_coeff_eleven)
  refine actual_rank_eq_of_eta_trace_and_coefficients f ?_ ?_
  · intro t ht
    have hz : 0 < (I * (t : ℂ)).im := by simpa
    have eq (τ : ℍ) : f τ = etaTrace τ := by
      have hs := formSum f τ
      simp_rw [hc] at hs
      exact hs.unique (formalEtaEleven_hasSum τ.im_pos)
    rw [eq, etaTrace, ofComplex_apply_of_im_pos hz]
  · intro n hn
    rw [← ha n]
    exact coefficients_eq_actual_of_hecke_relations a hOne hMul hPrime hGood h11 hBad n hn

#print axioms coeff_eleven_of_cusp_accuracy
#print axioms formalEtaEleven_coeff_one
#print axioms coefficients_of_cusp_samples
#print axioms rank_eq_of_cusp_samples_and_hecke

end BSD.ElevenA1
