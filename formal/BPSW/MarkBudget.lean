import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000

namespace BPSW.MarkBudget

private theorem scale {k : ℕ} (hk : 2 ≤ k) : 2*k^2 ≤ 2^(2*k) := by
  have hk₁ : k-1+1 = k := by omega
  have hp : k ≤ 2^(k-1) := by
    have hh : k-1 < (2 : ℕ)^(k-1) := Nat.lt_two_pow_self
    omega
  calc
    _ ≤ 2*(2^(k-1))^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hp _)
    _ = 2^(1+(k-1)*2) := by rw [← pow_mul, pow_add, pow_one]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

theorem threshold {k j : ℕ} (hk : 2^20 ≤ k) (hj : j < k^2) :
    2*k^2*2^((k+1+j)*k) ≤ 2^(k^4) := by
  have hk₂ : 2 ≤ k := (by decide : 2 ≤ (2 : ℕ)^20).trans hk
  have h₂ : 2*k ≤ k^2 := by rw [pow_two]; exact Nat.mul_le_mul_right _ hk₂
  have h₃ : 2*k^2 ≤ k^3 := by
    rw [show k^3 = k*k^2 from pow_succ' k 2]
    exact Nat.mul_le_mul_right _ hk₂
  have h₄ : 2*k^3 ≤ k^4 := by
    rw [show k^4 = k*k^3 from pow_succ' k 3]
    exact Nat.mul_le_mul_right _ hk₂
  have he : 2*k+(k+1+j)*k ≤ k^4 := calc
    _ ≤ 2*k+(k+k^2)*k := Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _
    _ = 2*k+k^2+k^3 := by ring
    _ ≤ _ := by nlinarith only [h₂, h₃, h₄]
  calc
    _ ≤ 2^(2*k)*2^((k+1+j)*k) := Nat.mul_le_mul_right _ (scale hk₂)
    _ = 2^(2*k+(k+1+j)*k) := (pow_add _ _ _).symm
    _ ≤ _ := Nat.pow_le_pow_right (by decide) he

theorem distinct {k : ℕ} (hk : 2^20 ≤ k) : k < 2^(k^4) := by
  have hk₁ : 1 ≤ k := (by decide : 1 ≤ (2 : ℕ)^20).trans hk
  have hp : k ≤ k^4 := by
    simpa only [pow_one] using Nat.pow_le_pow_right hk₁ (by decide : 1 ≤ 4)
  exact Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right (by decide) hp)

theorem step {k s : ℕ} (hk : 2^20 ≤ k) (hs : s ≤ (k^2+1)*k) :
    2+2*s+2*k^2+k^4*k^2 ≤ 2*k^6 := by
  have hk₄ : 4 ≤ k := (by decide : 4 ≤ (2 : ℕ)^20).trans hk
  have hk₃ : 3 ≤ k := (by decide : 3 ≤ 4).trans hk₄
  have hk₁ : 1 ≤ k := by omega
  have hs' : s ≤ k^3+k := hs.trans_eq (by ring)
  have ha : 2*k+2 ≤ k^2 := calc
    _ ≤ 4*k := by omega
    _ ≤ _ := by rw [pow_two]; exact Nat.mul_le_mul_right _ hk₄
  have hb : 3*k^2 ≤ k^3 := by
    rw [show k^3 = k*k^2 from pow_succ' k 2]
    exact Nat.mul_le_mul_right _ hk₃
  have hc : 3*k^3 ≤ k^4 := by
    rw [show k^4 = k*k^3 from pow_succ' k 3]
    exact Nat.mul_le_mul_right _ hk₃
  have hlocal : 2+2*s+2*k^2 ≤ k^6 :=
    (show 2+2*s+2*k^2 ≤ k^4 by nlinarith only [hs', ha, hb, hc]).trans
      (Nat.pow_le_pow_right hk₁ (by decide))
  rw [← pow_add]
  exact (Nat.add_le_add_right hlocal _).trans_eq (by ring)

theorem total {k : ℕ} (hk : 2^20 ≤ k) : k^6+2*k^6*k^2 ≤ k^9 := by
  have hk₃ : 3 ≤ k := (by decide : 3 ≤ (2 : ℕ)^20).trans hk
  have hk₁ : 1 ≤ k := by omega
  have hk₂ : 1 ≤ k^2 := Nat.one_le_pow _ _ hk₁
  have he : 1+2*k^2 ≤ k^3 := calc
    _ ≤ 3*k^2 := by omega
    _ ≤ _ := by
      rw [show k^3 = k*k^2 from pow_succ' k 2]
      exact Nat.mul_le_mul_right _ hk₃
  calc
    _ = k^6*(1+2*k^2) := by ring
    _ ≤ k^6*k^3 := Nat.mul_le_mul_left _ he
    _ = _ := (pow_add _ _ _).symm

end BPSW.MarkBudget

#check @BPSW.MarkBudget.threshold
#check @BPSW.MarkBudget.distinct
#check @BPSW.MarkBudget.step
#check @BPSW.MarkBudget.total
#print axioms BPSW.MarkBudget.threshold
#print axioms BPSW.MarkBudget.distinct
#print axioms BPSW.MarkBudget.step
#print axioms BPSW.MarkBudget.total
