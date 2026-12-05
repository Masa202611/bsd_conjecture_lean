module

public import Mathlib.RingTheory.Coprime.Basic
public import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Tactic.NormNum

/-! Divisibility after local observation and after restriction with a trace. -/

@[expose] public section

namespace BSD.LocalDivisibility

/-- If `n * d` kills the group and `n` and `d` are coprime, multiplication by `d`
detects the `n`-multiples. -/
theorem exists_zsmul_eq_iff_of_mul_zsmul_eq_zero {G : Type*} [AddCommGroup G]
    {n d : ℤ} (hcop : IsCoprime n d) (hann : ∀ x : G, (n * d) • x = 0) (x : G) :
    (∃ y : G, n • y = x) ↔ d • x = 0 := by
  obtain ⟨a, b, hab⟩ := hcop
  constructor
  · rintro ⟨y, rfl⟩
    rw [← mul_zsmul, mul_comm, hann]
  · intro hx
    refine ⟨a • x, ?_⟩
    calc
      n • (a • x) = (a * n) • x := by rw [mul_comm, mul_zsmul]
      _ = (a * n + b * d) • x := by rw [add_zsmul, mul_zsmul x b d, hx, zsmul_zero, add_zero]
      _ = x := by rw [hab, one_zsmul]

/-- If trace after restriction is multiplication by `d` and `n` is coprime to
`d`, then restriction reflects divisibility by `n`. -/
theorem exists_zsmul_eq_map_iff_of_coprime_trace {G H : Type*}
    [AddCommGroup G] [AddCommGroup H] {n d : ℤ} (hcop : IsCoprime n d)
    (res : G →+ H) (trace : H →+ G) (htrace : ∀ x : G, trace (res x) = d • x) (x : G) :
    (∃ y : H, n • y = res x) ↔ (∃ y : G, n • y = x) := by
  obtain ⟨a, b, hab⟩ := hcop
  constructor
  · rintro ⟨y, hy⟩
    have hy' : n • trace y = d • x := by rw [← map_zsmul, hy, htrace]
    refine ⟨a • x + b • trace y, ?_⟩
    calc
      n • (a • x + b • trace y) = a • (n • x) + b • (n • trace y) := by
        simp only [zsmul_add, ← mul_zsmul, mul_comm]
      _ = (a * n + b * d) • x := by rw [hy', add_zsmul, mul_zsmul, mul_zsmul]
      _ = x := by rw [hab, one_zsmul]
  · rintro ⟨y, hy⟩
    exact ⟨res y, by rw [← map_zsmul, hy]⟩

/-- Local tests can establish saturation of the range of a coefficient map.
The detection hypothesis is on coefficients. Cancellation in the ambient group
then identifies an arbitrary divisor of a point in the range. -/
theorem mem_range_of_zsmul_mem_range_of_local_tests {C G : Type*}
    [AddCommGroup C] [AddCommGroup G] {ι : Type*} {H : ι → Type*}
    [∀ i, AddCommGroup (H i)] (n : ℤ) (f : C →+ G) (loc : ∀ i, G →+ H i)
    (hdetect : ∀ x : C, (∀ i, ∃ z : H i, n • z = loc i (f x)) → ∃ y : C, n • y = x)
    (hcancel : Function.Injective (fun y : G ↦ n • y)) {y : G}
    (hy : n • y ∈ f.range) : y ∈ f.range := by
  obtain ⟨x, hx⟩ := hy
  obtain ⟨w, hw⟩ := hdetect x fun i ↦ ⟨loc i y, by rw [← map_zsmul, hx]⟩
  refine ⟨w, hcancel ?_⟩
  change n • f w = n • y
  rw [← map_zsmul, hw, hx]

/-- Coprimality cannot be dropped: multiplication by five followed by the
identity is a trace relation of degree five, and it makes `1` a fivefold multiple. -/
theorem five_mul_one_does_not_reflect_five_divisibility :
    (∃ y : ℤ, (5 : ℤ) • y = (5 : ℤ)) ∧ ¬ ∃ y : ℤ, (5 : ℤ) • y = (1 : ℤ) := by
  refine ⟨⟨1, by norm_num⟩, ?_⟩
  rintro ⟨y, hy⟩
  have h : (5 : ℤ) ∣ 1 := ⟨y, by simpa only [Int.zsmul_eq_mul] using hy.symm⟩
  norm_num at h

#print axioms exists_zsmul_eq_iff_of_mul_zsmul_eq_zero
#print axioms exists_zsmul_eq_map_iff_of_coprime_trace
#print axioms mem_range_of_zsmul_mem_range_of_local_tests
#print axioms five_mul_one_does_not_reflect_five_divisibility

end BSD.LocalDivisibility
