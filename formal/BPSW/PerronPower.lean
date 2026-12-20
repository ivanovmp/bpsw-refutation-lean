import BPSW.MassConvolution
import BPSW.SieveDyadic
import BPSW.SievePowers
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000

open scoped BigOperators Classical ArithmeticFunction
open ArithmeticFunction

namespace BPSW.PerronPower

private theorem root_le {b H : ℕ} (hb : 2 ≤ b) (hsize : b^1000 ≤ H) :
    Nat.sqrt (2*H) * b^244 ≤ H := by
  have hb₁ : 1 ≤ b := by omega
  have hroom : 2*b^(244*2) ≤ H := calc
    _ ≤ b * b^(244*2) := Nat.mul_le_mul_right _ hb
    _ = b^(1+244*2) := by rw [pow_add, pow_one]
    _ ≤ b^1000 := Nat.pow_le_pow_right hb₁ (by decide)
    _ ≤ H := hsize
  apply (Nat.pow_le_pow_iff_left (by decide : (2 : ℕ) ≠ 0)).mp
  rw [mul_pow, ← pow_mul]
  calc
    _ ≤ (2*H) * b^(244*2) := Nat.mul_le_mul_right _ (Nat.sqrt_le' _)
    _ = H * (2*b^(244*2)) := by ring
    _ ≤ H^2 := by rw [pow_two]; exact Nat.mul_le_mul_left _ hroom

theorem bound {b H A C w : ℕ} (hb : 2 ≤ b) (hsize : b^1000 ≤ H) (hw : w < H)
    (ha : H ≤ A) (hc : C ≤ 2*H) (htop : 2*H ≤ 2^b) :
    (∑ n ∈ Finset.Ioc A C, |Λ n - MassConvolution.P w n|) ≤ (H : ℝ)/(b : ℝ)^242 := by
  let T := (Finset.Ioc A C).filter (fun n => IsPrimePow n ∧ ¬n.Prime)
  have he : (∑ n ∈ Finset.Ioc A C, |Λ n - MassConvolution.P w n|) = ∑ n ∈ T, Λ n := by
    unfold T
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hwin : w < n := hw.trans (ha.trans_lt (Finset.mem_Ioc.mp hn).1)
    by_cases hprime : n.Prime
    · simp [MassConvolution.P, hprime, hwin, vonMangoldt_apply_prime hprime]
    · by_cases hpow : IsPrimePow n
      · simp [MassConvolution.P, hprime, hpow, abs_of_nonneg vonMangoldt_nonneg]
      · simp [MassConvolution.P, hprime, hpow, vonMangoldt_eq_zero_iff.mpr hpow]
  have hb₀ : 0 < (b : ℝ) := by exact_mod_cast (show 0 < b by omega)
  have hcount : (T.card : ℝ) ≤ (Nat.sqrt (2*H) : ℝ) * b := by
    exact_mod_cast (SievePowers.count (a := A) hc htop)
  have hroot : (Nat.sqrt (2*H) : ℝ) * (b : ℝ)^244 ≤ H := by
    exact_mod_cast root_le hb hsize
  rw [he]
  calc
    _ ≤ ∑ _n ∈ T, (b : ℝ) := by
      refine Finset.sum_le_sum fun n hn => ?_
      obtain ⟨hl, hu⟩ := Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1
      have hn₀ : 0 < (n : ℝ) := by exact_mod_cast (Nat.zero_le A).trans_lt hl
      have hu' : (n : ℝ) ≤ (2 : ℝ)^b := by exact_mod_cast (hu.trans (hc.trans htop))
      exact vonMangoldt_le_log.trans (calc
        Real.log n ≤ Real.log ((2 : ℝ)^b) := Real.log_le_log hn₀ hu'
        _ = (b : ℝ) * Real.log 2 := Real.log_pow _ _
        _ ≤ b := mul_le_of_le_one_right hb₀.le SieveDyadic.log_bounds.2)
    _ = (T.card : ℝ) * b := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((Nat.sqrt (2*H) : ℝ) * b) * b := mul_le_mul_of_nonneg_right hcount hb₀.le
    _ ≤ (H : ℝ) / (b : ℝ)^242 := by
      apply (le_div_iff₀ (pow_pos hb₀ _)).2
      calc
        _ = (Nat.sqrt (2*H) : ℝ) * (b : ℝ)^244 := by ring
        _ ≤ H := hroot

end BPSW.PerronPower

#check @BPSW.PerronPower.bound
#print axioms BPSW.PerronPower.bound
