import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option Elab.async false
set_option maxHeartbeats 850000

namespace BPSW.SignalDegree

theorem bound {b y X Y J P m : ℕ} (hb : 32 ≤ b) (hX : X = 2^b) (hY : Y = 2^y)
    (hJ : J = b/(y+1)) (hP : P = 100*(b+1)) (hm : m = P*X*b^288) :
    (2*Y)^J ≤ X ∧ X = Y^J*2^(J+b%(y+1)) ∧
      2*Real.log X ≤ (P:ℝ) ∧
      2*(m:ℝ)+1+(P:ℝ)*(X:ℝ)*(1+Real.log X) ≤ 4*(m:ℝ) := by
  have hdiv : (y+1)*J ≤ b := by
    rw [hJ, Nat.mul_comm]
    exact Nat.div_mul_le_self _ _
  have hsplit : b = y*J + (J+b%(y+1)) := calc
    b = b%(y+1)+(y+1)*(b/(y+1)) := (Nat.mod_add_div b (y+1)).symm
    _ = _ := by rw [← hJ]; ring
  have hpow : (2*Y)^J ≤ X := calc
    _ = (2:ℕ)^((y+1)*J) := by rw [hY, ← pow_succ', ← pow_mul]
    _ ≤ _ := by rw [hX]; exact Nat.pow_le_pow_right (by decide) hdiv
  have heq : X = Y^J*2^(J+b%(y+1)) := calc
    _ = (2:ℕ)^b := hX
    _ = (2:ℕ)^(y*J+(J+b%(y+1))) := congrArg (fun z : ℕ => 2^z) hsplit
    _ = _ := by rw [hY, pow_add, pow_mul]
  have hb₀ : 0 < b := by omega
  have hX₀ : 0 < X := by rw [hX]; positivity
  have hP₀ : 0 < P := by rw [hP]; positivity
  have hm₀ : 0 < m := by rw [hm]; positivity
  have hm₁ : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m from hm₀)
  have hPR : (P:ℝ) = 100*((b:ℝ)+1) := by exact_mod_cast hP
  have hmR : (m:ℝ) = (P:ℝ)*(X:ℝ)*(b:ℝ)^288 := by exact_mod_cast hm
  have hb₂ : (2:ℝ) ≤ b := by exact_mod_cast (show 2 ≤ b by omega)
  have hb₁ : (1:ℝ) ≤ b := (by norm_num : (1:ℝ) ≤ 2).trans hb₂
  have hlog2 := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)
  norm_num at hlog2
  have hlog : Real.log X ≤ (b:ℝ) := calc
    _ = (b:ℝ)*Real.log 2 := by rw [hX, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
    _ ≤ (b:ℝ)*1 := mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg _)
    _ = _ := mul_one _
  refine ⟨hpow, heq, by linarith only [hlog, hPR, hb₁], ?_⟩
  have hscale : 1+Real.log X ≤ (b:ℝ)^288 := calc
    _ ≤ 1+(b:ℝ) := add_le_add le_rfl hlog
    _ ≤ 2*(b:ℝ) := by linarith only [hb₁]
    _ ≤ (b:ℝ)^2 := by
      rw [pow_two]
      exact mul_le_mul_of_nonneg_right hb₂ (Nat.cast_nonneg _)
    _ ≤ _ := pow_le_pow_right₀ hb₁ (by decide)
  have hcost : (P:ℝ)*(X:ℝ)*(1+Real.log X) ≤ m := by
    rw [hmR]
    exact mul_le_mul_of_nonneg_left hscale (by positivity)
  linarith only [hcost, hm₁]

end BPSW.SignalDegree

#check @BPSW.SignalDegree.bound
#print axioms BPSW.SignalDegree.bound