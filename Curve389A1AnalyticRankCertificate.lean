module

public import Curve389A1MellinBound
public import Curve389A1HeckePeriods

/-! The winding-symbol certificate and the analytic rank-two criterion. -/

@[expose] public section

namespace BSD.Curve389A1

open Filter SparsePeriodCertificate
open scoped Topology

/-- The period normalization may include any nonzero constant. Once the
completed function is tied to that period pairing, the checked winding
certificate supplies its exact central vanishing. -/
theorem analyticOrderAt_eq_two_of_period_certificate {F : ℂ → ℂ}
    (hAnalytic : AnalyticAt ℂ F 1)
    (hEven : (fun s => F (2 - s)) =ᶠ[𝓝 1] F)
    (hUpper : analyticOrderAt F 1 ≤ 2)
    {potential : ℤ × ℤ → ℂ} {period : ℕ → ℂ}
    (hCusp : ∀ a b, SameCusp a b → potential a = potential b)
    (hEdge : EdgePeriods potential period)
    (hManin : ∀ i < 390, ∀ threeTerms row,
      maninRow i threeTerms = some row → evaluate period row = 0)
    (hHecke : ∀ i < 390, heckePeriodValue potential period i = 0)
    {normalization : ℂ} (hNormalization : normalization ≠ 0)
    (hCentralPeriod : potential (1, 0) - potential (0, 1) = normalization * F 1) :
    analyticOrderAt F 1 = 2 := by
  have hCuspsEqual := infinity_potential_eq_zero_cusp_of_hecke_periods hCusp hEdge hManin hHecke
  have hProduct : normalization * F 1 = 0 :=
    hCentralPeriod.symm.trans (sub_eq_zero.mpr hCuspsEqual)
  exact analyticOrderAt_eq_two_of_even_center_zero hAnalytic hEven
    ((mul_eq_zero.mp hProduct).resolve_left hNormalization) hUpper

#print axioms analyticOrderAt_eq_two_of_period_certificate

end BSD.Curve389A1
