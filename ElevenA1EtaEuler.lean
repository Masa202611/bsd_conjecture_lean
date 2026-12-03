module

public import ElevenA1TProd
public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The level-11 eta Euler product on the imaginary axis

The frequency parameter b is 2π in the classical eta product. The
identities below work for every positive real b and use Mathlib's
complex exponential and unconditional infinite products.
-/

@[expose] public section

namespace BSD.ElevenA1

open scoped BigOperators Topology

/-- The q-exponential with frequency b and width h. -/
noncomputable def etaQ (b : ℝ) (h z : ℂ) : ℂ :=
  Complex.exp ((b : ℂ) * Complex.I * z / h)

/-- The Euler product expression of eta, with frequency b. -/
noncomputable def etaEulerProduct (b : ℝ) (z : ℂ) : ℂ :=
  etaQ b 24 z * ∏' n : ℕ, (1 - etaQ b 1 z ^ (n + 1))

/-- The product eta(z)² eta(11z)² in its exponential form. -/
noncomputable def levelElevenEtaEulerProduct (b : ℝ) (z : ℂ) : ℂ :=
  etaEulerProduct b z ^ 2 * etaEulerProduct b (11 * z) ^ 2

private theorem etaQ_scale (b : ℝ) (h z : ℂ) (n : ℕ) :
    etaQ b h ((n : ℂ) * z) = etaQ b h z ^ n := by
  simpa only [etaQ, mul_assoc] using
    Complex.exp_nsmul' z ((b : ℂ) * Complex.I) h n

private theorem etaQ_prefactor_pow (b : ℝ) (z : ℂ) :
    etaQ b 24 z ^ 24 = etaQ b 1 z := by
  simp only [etaQ, div_one, ← Complex.exp_natCast_mul]
  congr 1
  ring

private theorem etaQ_imaginary (b t : ℝ) :
    etaQ b 1 (Complex.I * (t : ℂ)) = (Real.exp (-(b * t)) : ℂ) := by
  rw [etaQ, div_one, Complex.ofReal_exp]
  apply congrArg Complex.exp
  rw [Complex.ofReal_neg, Complex.ofReal_mul]
  calc
    (b : ℂ) * Complex.I * (Complex.I * (t : ℂ)) =
        ((b : ℂ) * (t : ℂ)) * (Complex.I * Complex.I) := by ring
    _ = -((b : ℂ) * (t : ℂ)) := by rw [Complex.I_mul_I, mul_neg_one]

private theorem continuous_realEmbedding : Continuous Complex.ofRealHom := by
  change Continuous (fun x : ℝ => (x : ℂ))
  apply Metric.continuous_iff.2
  intro x ε hε
  refine ⟨ε, hε, ?_⟩
  intro y hy
  simpa only [dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real] using hy

theorem levelElevenEtaEulerProduct_imaginary {b t : ℝ} (hb : 0 < b) (ht : 0 < t) :
    levelElevenEtaEulerProduct b (Complex.I * (t : ℂ)) =
      (levelElevenQProduct (Real.exp (-(b * t))) : ℂ) := by
  let q := Real.exp (-(b * t))
  let z := Complex.I * (t : ℂ)
  have hq₀ : 0 ≤ q := (Real.exp_pos _).le
  have hq₁ : q < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos hb ht))
  have hq : etaQ b 1 z = (q : ℂ) := etaQ_imaginary b t
  have h24 : etaQ b 24 z ^ 24 = (q : ℂ) := (etaQ_prefactor_pow b z).trans hq
  have hs1 : etaQ b 1 (11 * z) = (q : ℂ) ^ 11 := by
    simpa only [Nat.cast_ofNat, hq] using etaQ_scale b 1 z 11
  have hs24 : etaQ b 24 (11 * z) = etaQ b 24 z ^ 11 := by
    simpa only [Nat.cast_ofNat] using etaQ_scale b 24 z 11
  have hprod := map_levelElevenQProduct_eq_tprod Complex.ofRealHom continuous_realEmbedding hq₀ hq₁
  change levelElevenEtaEulerProduct b z = (levelElevenQProduct q : ℂ)
  unfold levelElevenEtaEulerProduct etaEulerProduct
  rw [hs24, hs1, hq]
  calc
    _ = etaQ b 24 z ^ 24 * (∏' n : ℕ, (1 - (q : ℂ) ^ (n + 1))) ^ 2 *
          (∏' n : ℕ, (1 - ((q : ℂ) ^ 11) ^ (n + 1))) ^ 2 := by ring
    _ = (levelElevenQProduct q : ℂ) := by
      rw [h24]
      simpa only [Complex.ofRealHom_eq_coe] using hprod.symm

theorem levelElevenEtaEulerProduct_re_pos {b t : ℝ} (hb : 0 < b) (ht : 0 < t) :
    0 < (levelElevenEtaEulerProduct b (Complex.I * (t : ℂ))).re := by
  rw [levelElevenEtaEulerProduct_imaginary hb ht, Complex.ofReal_re]
  exact levelElevenQProduct_pos (Real.exp_pos _)
    (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos hb ht)))

private theorem realQProduct_half_le_of_le_third {q : ℝ} (hq₀ : 0 ≤ q) (hq : q ≤ 1 / 3) :
    1 / 2 ≤ realQProduct q := by
  have hq₁ : q < 1 := hq.trans_lt (by norm_num)
  have hcut : q ^ (0 + 1) ≤ (1 - q) / 2 := by
    simp only [zero_add, pow_one]
    linarith
  simpa [partialQProduct] using partialQProduct_half_le_realQProduct hq₀ hq₁ hcut

theorem levelElevenQProduct_ge_q_div_sixteen {q : ℝ} (hq₀ : 0 ≤ q) (hq : q ≤ 1 / 3) :
    q / 16 ≤ levelElevenQProduct q := by
  have hq₁ : q ≤ 1 := hq.trans (by norm_num)
  have hq11 : q ^ 11 ≤ q := calc
    q ^ 11 = q * q ^ 10 := pow_succ' q 10
    _ ≤ q := mul_le_of_le_one_right hq₀ (pow_le_one₀ hq₀ hq₁)
  have h1 := realQProduct_half_le_of_le_third hq₀ hq
  have h11 := realQProduct_half_le_of_le_third (pow_nonneg hq₀ 11) (hq11.trans hq)
  have hhalf : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hm := mul_le_mul (pow_le_pow_left₀ hhalf h1 2) (pow_le_pow_left₀ hhalf h11 2)
    (sq_nonneg (1 / 2 : ℝ)) (sq_nonneg (realQProduct q))
  calc
    q / 16 = q * ((1 / 2 : ℝ) ^ 2 * (1 / 2 : ℝ) ^ 2) := by ring
    _ ≤ q * (realQProduct q ^ 2 * realQProduct (q ^ 11) ^ 2) :=
      mul_le_mul_of_nonneg_left hm hq₀
    _ = levelElevenQProduct q := by rw [levelElevenQProduct, mul_assoc]

/-- A uniform positive lower bound on the interval [1,2] for the Mellin integrand. -/
theorem levelElevenEtaEulerProduct_re_ge_on_Icc {b t : ℝ}
    (hb : 2 ≤ b) (ht₁ : 1 ≤ t) (ht₂ : t ≤ 2) :
    Real.exp (-(b * 2)) / 16 ≤ (levelElevenEtaEulerProduct b (Complex.I * (t : ℂ))).re := by
  have hb₀ : 0 < b := lt_of_lt_of_le (by norm_num) hb
  have ht₀ : 0 < t := lt_of_lt_of_le (by norm_num) ht₁
  have hbt : 2 ≤ b * t := calc
    2 ≤ b := hb
    _ ≤ b * t := le_mul_of_one_le_right hb₀.le ht₁
  have he : 3 ≤ Real.exp (b * t) :=
    (show 3 ≤ b * t + 1 by linarith).trans (Real.add_one_le_exp _)
  have hq : Real.exp (-(b * t)) ≤ 1 / 3 := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) he
  have hlow : Real.exp (-(b * 2)) ≤ Real.exp (-(b * t)) :=
    Real.exp_le_exp_of_le (neg_le_neg (mul_le_mul_of_nonneg_left ht₂ hb₀.le))
  rw [levelElevenEtaEulerProduct_imaginary hb₀ ht₀, Complex.ofReal_re]
  exact (div_le_div_of_nonneg_right hlow (by norm_num)).trans
    (levelElevenQProduct_ge_q_div_sixteen (Real.exp_pos _).le hq)

#print axioms levelElevenEtaEulerProduct_imaginary
#print axioms levelElevenEtaEulerProduct_re_pos
#print axioms levelElevenQProduct_ge_q_div_sixteen
#print axioms levelElevenEtaEulerProduct_re_ge_on_Icc

end BSD.ElevenA1
