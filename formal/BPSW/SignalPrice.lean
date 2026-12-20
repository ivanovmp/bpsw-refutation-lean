import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option Elab.async false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

namespace BPSW.SignalPrice

theorem bound {b X L P m : ℕ} (hb : 32 ≤ b) (hX : X = 2^b)
    (hL : 0 < L) (hXL : X ≤ 4*L) (hP : P = 100*(b+1)) (hm : m = P*X*b^288) :
    2*Real.log (↑(2*X:ℕ):ℝ) ≤ (P:ℝ) ∧
      (2*(m:ℝ)+1 + (P:ℝ)*↑(2*X:ℕ)*(1+Real.log ↑(2*X:ℕ))) *
        (128*(L:ℝ)*(b:ℝ)^12)/(L:ℝ)^2 ≤ (P:ℝ)*6000*(b:ℝ)^300 := by
  have hb₁ : (1:ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
  have hLP : (0:ℝ) < L := by exact_mod_cast hL
  have hL₁ : (1:ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L from hL)
  have hP₁ : (1:ℝ) ≤ P := by exact_mod_cast (show 1 ≤ P by omega)
  have hPR : (P:ℝ) = 100*((b:ℝ)+1) := by exact_mod_cast hP
  have hmR : (m:ℝ) = (P:ℝ)*(X:ℝ)*(b:ℝ)^288 := by exact_mod_cast hm
  have hXLR : (X:ℝ) ≤ 4*(L:ℝ) := by exact_mod_cast hXL
  have hbpow : (b:ℝ) ≤ (b:ℝ)^288 := by
    simpa only [pow_one] using (pow_le_pow_right₀ hb₁ (by decide : 1 ≤ 288))
  have hlogEq : Real.log (↑(2*X:ℕ):ℝ) = ((b:ℝ)+1)*Real.log 2 := by
    rw [show 2*X = (2:ℕ)^(b+1) by rw [hX, pow_succ'], Nat.cast_pow, Nat.cast_ofNat, Real.log_pow,
      Nat.cast_add, Nat.cast_one]
  have hlog2 := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)
  norm_num at hlog2
  have hlog : Real.log (↑(2*X:ℕ):ℝ) ≤ 2*(b:ℝ) := by
    have ht := mul_le_mul_of_nonneg_left hlog2 (show 0 ≤ (b:ℝ)+1 by positivity)
    rw [hlogEq]
    linarith only [ht, hb₁]
  constructor
  · linarith only [hlog, hPR, hb₁]
  have hmain : 2*(m:ℝ) ≤ 8*(P:ℝ)*(L:ℝ)*(b:ℝ)^288 := calc
    _ = (2*(P:ℝ)*(b:ℝ)^288)*(X:ℝ) := by rw [hmR]; ring
    _ ≤ (2*(P:ℝ)*(b:ℝ)^288)*(4*(L:ℝ)) := mul_le_mul_of_nonneg_left hXLR (by positivity)
    _ = _ := by ring
  have hone : 1 ≤ (P:ℝ)*(L:ℝ)*(b:ℝ)^288 := by
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hP₁ hL₁) (hb₁.trans hbpow)
  have hlog' : 1 + Real.log (↑(2*X:ℕ):ℝ) ≤ 3*(b:ℝ)^288 := by
    linarith only [hlog, hb₁, hbpow]
  have hcross : (P:ℝ)*↑(2*X:ℕ)*(1+Real.log ↑(2*X:ℕ)) ≤
      24*(P:ℝ)*(L:ℝ)*(b:ℝ)^288 := calc
    _ ≤ (P:ℝ)*↑(2*X:ℕ)*(3*(b:ℝ)^288) := mul_le_mul_of_nonneg_left hlog' (by positivity)
    _ = (6*(P:ℝ)*(b:ℝ)^288)*(X:ℝ) := by push_cast; ring
    _ ≤ (6*(P:ℝ)*(b:ℝ)^288)*(4*(L:ℝ)) := mul_le_mul_of_nonneg_left hXLR (by positivity)
    _ = _ := by ring
  have hsum : 2*(m:ℝ)+1 + (P:ℝ)*↑(2*X:ℕ)*(1+Real.log ↑(2*X:ℕ)) ≤
      33*(P:ℝ)*(L:ℝ)*(b:ℝ)^288 := by
    calc
      _ ≤ 8*(P:ℝ)*(L:ℝ)*(b:ℝ)^288 + (P:ℝ)*(L:ℝ)*(b:ℝ)^288 +
          24*(P:ℝ)*(L:ℝ)*(b:ℝ)^288 := add_le_add (add_le_add hmain hone) hcross
      _ = _ := by ring
  calc
    _ ≤ (33*(P:ℝ)*(L:ℝ)*(b:ℝ)^288)*(128*(L:ℝ)*(b:ℝ)^12)/(L:ℝ)^2 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hsum (by positivity)) (sq_nonneg _)
    _ = (P:ℝ)*4224*(b:ℝ)^300 := by
      field_simp [hLP.ne']
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by norm_num) (Nat.cast_nonneg P)) (by positivity)

end BPSW.SignalPrice

#check @BPSW.SignalPrice.bound
#print axioms BPSW.SignalPrice.bound