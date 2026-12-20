import Mathlib.NumberTheory.Chebyshev
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option Elab.async false
set_option maxHeartbeats 650000
open scoped BigOperators Classical

namespace BPSW.SieveChebyshev

private theorem theta_lower {x : ℕ} (hx : 64^4 ≤ x) :
    Real.log 2 * (x : ℝ) / 2 ≤ Chebyshev.theta (x : ℝ) := by
  let z := Real.sqrt (Real.sqrt (x : ℝ))
  have hz0 : 0 ≤ z := Real.sqrt_nonneg _
  have hz2 : z^2 = Real.sqrt (x : ℝ) := Real.sq_sqrt (Real.sqrt_nonneg _)
  have hz4 : z^4 = (x : ℝ) := by
    rw [show (4 : ℕ) = 2*2 by decide, pow_mul, hz2, Real.sq_sqrt (Nat.cast_nonneg x)]
  have hxR : (64 : ℝ)^4 ≤ (x : ℝ) := by exact_mod_cast hx
  have hz : (64 : ℝ) ≤ z :=
    (pow_le_pow_iff_left₀ (by norm_num) hz0 (by decide : (4 : ℕ) ≠ 0)).mp (hxR.trans_eq hz4.symm)
  have hzPos : 0 < z := by linarith
  have hx1 : (1 : ℝ) ≤ x := by exact_mod_cast (show 1 ≤ x by omega)
  have hlog : Real.log (x : ℝ) ≤ 4*z := by
    rw [← hz4, Real.log_pow]
    norm_num
    linarith [Real.log_le_sub_one_of_pos hzPos]
  have hlog2 : (1/2 : ℝ) ≤ Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at h
    linarith
  have hlog2Upper : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at h
    exact h
  have hlogAdd : Real.log ((x : ℝ)+1) ≤ 1+4*z := by
    have h := Real.log_le_log (by linarith : 0 < (x : ℝ) + 1)
      (by linarith : (x : ℝ)+1 ≤ 2*x)
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by linarith : (x : ℝ) ≠ 0)] at h
    linarith only [h,hlog,hlog2Upper]
  have hLogSqrt : 2 * Real.sqrt (x : ℝ) * Real.log (x : ℝ) ≤ 8*z^3 := by
    rw [← hz2]
    calc
      _ ≤ 2*z^2*(4*z) := mul_le_mul_of_nonneg_left hlog (by positivity)
      _ = _ := by ring
  have hLarge : 8*z^3 ≤ (x : ℝ)/8 := by
    have h := mul_le_mul_of_nonneg_left hz (pow_nonneg hz0 3)
    rw [← pow_succ, hz4] at h
    linarith
  have hSmall : 1+4*z ≤ (x : ℝ)/8 := by
    have h3 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 64) hz 3
    have h := mul_le_mul_of_nonneg_left h3 hz0
    rw [← pow_succ', hz4] at h
    norm_num at h
    linarith
  have hScaled := mul_le_mul_of_nonneg_right hlog2 (Nat.cast_nonneg x : (0 : ℝ) ≤ x)
  linarith only [Chebyshev.theta_ge x, hScaled, hLarge, hSmall, hlogAdd, hLogSqrt]

private theorem theta_add {a b : ℕ} (hab : a ≤ b) :
    Chebyshev.theta (a : ℝ) + (∑ p ∈ (Finset.Ioc a b).filter Nat.Prime, Real.log p) =
      Chebyshev.theta (b : ℝ) := by
  simp only [Chebyshev.theta, Nat.floor_natCast, Finset.sum_filter]
  exact Finset.sum_Ioc_consecutive _ (Nat.zero_le a) hab

/-- A fixed logarithmic mass is already present in one multiplicative block. -/
theorem block : ∃ T₀ : ℕ, ∀ T : ℕ, T₀ ≤ T →
    Real.log 2 / 4 ≤ ∑ p ∈ (Finset.Ioc T (8*T)).filter Nat.Prime, Real.log p / (p : ℝ) := by
  refine ⟨64^4, fun T hT => ?_⟩
  let S := (Finset.Ioc T (8*T)).filter Nat.Prime
  have hT8 : T ≤ 8*T := by omega
  have hpos : (0 : ℝ) < (↑(8*T : ℕ) : ℝ) := by exact_mod_cast (show 0 < 8*T by omega)
  have hLower := theta_lower (hT.trans hT8)
  have hUpper := Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg T : (0 : ℝ) ≤ T)
  have hLog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2^2 by norm_num, Real.log_pow]
    norm_num
  rw [hLog4] at hUpper
  have hAdd := theta_add hT8
  have hMass : Real.log 2 / 4 * (↑(8*T : ℕ) : ℝ) ≤ ∑ p ∈ S, Real.log p := by
    change Chebyshev.theta (T : ℝ) + (∑ p ∈ S, Real.log p) =
      Chebyshev.theta (↑(8*T : ℕ) : ℝ) at hAdd
    rw [← hAdd] at hLower
    push_cast at hLower ⊢
    linarith only [hLower,hUpper]
  calc
    _ ≤ (∑ p ∈ S, Real.log p) / (↑(8*T : ℕ) : ℝ) := (le_div_iff₀ hpos).mpr hMass
    _ = ∑ p ∈ S, Real.log p / (↑(8*T : ℕ) : ℝ) := Finset.sum_div ..
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro p hp
      obtain ⟨hpI, hpPrime⟩ := Finset.mem_filter.mp hp
      have hp0 : (0 : ℝ) < p := by exact_mod_cast hpPrime.pos
      have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hpPrime.one_le
      exact div_le_div_of_nonneg_left (Real.log_nonneg hp1) hp0
        (Nat.cast_le.mpr (Finset.mem_Ioc.mp hpI).2)

end BPSW.SieveChebyshev

#check @BPSW.SieveChebyshev.block
#print axioms BPSW.SieveChebyshev.block
