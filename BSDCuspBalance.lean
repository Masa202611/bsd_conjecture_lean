module

public import BSDDiscriminantObstruction

/-! Allocation of discriminant powers between two cusps.
The two rows apply to the local parameters at infinity and zero respectively.
The inequalities concern orders only. -/

@[expose] public section

namespace BSD

open Filter UpperHalfPlane
open scoped Topology

def FitsOrders (p m n a b : ℕ) : Prop :=
  0 < a+b ∧ a+p*b ≤ 6*(a+b)*m ∧ p*a+b ≤ 6*(a+b)*n

theorem necessary_orders {p m n a b : ℕ} (h : FitsOrders p m n a b) :
    p+1 ≤ 6*(m+n) := by
  apply Nat.le_of_mul_le_mul_left _ h.1
  calc
    (a+b)*(p+1) = (a+p*b)+(p*a+b) := by ring
    _ ≤ 6*(a+b)*m + 6*(a+b)*n := Nat.add_le_add h.2.1 h.2.2
    _ = (a+b)*(6*(m+n)) := by ring

/-- Allocate just enough order to the zero cusp when it has a simple zero. -/
theorem sharp_allocation {p m : ℕ} (hp : 6 ≤ p) :
    (∃ a b, FitsOrders p m 1 a b) ↔ p+1 ≤ 6*(m+1) := by
  constructor
  · rintro ⟨a,b,h⟩
    exact necessary_orders h
  intro h
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hp
  refine ⟨5,k,by omega,?_,?_⟩
  · calc
      5+(6+k)*k = (5+k)*(1+k) := by ring
      _ ≤ (5+k)*(6*m) := Nat.mul_le_mul_left _ (by omega)
      _ = 6*(5+k)*m := by ring
  · omega

theorem level389_threshold (m : ℕ) :
    (∃ a b, FitsOrders 389 m 1 a b) ↔ 64 ≤ m := by
  rw [sharp_allocation (by decide)]
  omega

/-- Leading term after redistributing powers in a local parameter.
The two input limits need no assumption on the numerator. -/
theorem weighted_leading {q d e : ℍ → ℂ} {r s : ℕ}
    (hd : Tendsto (fun z => d z / q z ^ r) atImInfty (𝓝 1))
    (he : Tendsto (fun z => e z / q z ^ s) atImInfty (𝓝 1)) (a b : ℕ) :
    Tendsto (fun z => d z ^ a * e z ^ b / q z ^ (r*a+s*b)) atImInfty (𝓝 1) := by
  simpa only [div_pow, one_pow, one_mul, pow_add, pow_mul, div_mul_div_comm] using
    (hd.pow a).mul (he.pow b)

#print axioms necessary_orders
#print axioms sharp_allocation
#print axioms level389_threshold
#print axioms weighted_leading

end BSD
