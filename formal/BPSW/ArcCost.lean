import BPSW.ArcFold

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.ArcCost


variable {b N Y : ℕ} {c : ℝ}

theorem price (hb : 32 ≤ b) (hY : 0 < Y) (hh : Real.log (↑(2*N:ℕ):ℝ) ≤ b)
    (hc : c ≤ 5*(b:ℝ)^192/Y) :
    4*(Y:ℝ)^2/↑(b^224:ℕ) *
      (3 * c * (((b:ℝ)^4)^2 * (2*(↑(2*N:ℕ):ℝ)*(1+Real.log (↑(2*N:ℕ):ℝ))^4))) ≤
        (N:ℝ)*Y/(b:ℝ)^10 / 8 := by
  have hb' : (32:ℝ) ≤ b := by exact_mod_cast hb
  have hb0 : (0:ℝ) < b := by linarith
  have hx : 0 ≤ Real.log (↑(2*N:ℕ):ℝ) := by
    by_cases h : N = 0
    · simp [h]
    exact Real.log_nonneg (by exact_mod_cast (show 1 ≤ 2*N by omega))
  have hl := pow_le_pow_left₀ (by positivity : 0 ≤ 1+Real.log (↑(2*N:ℕ):ℝ))
    (show 1+Real.log (↑(2*N:ℕ):ℝ) ≤ 2*(b:ℝ) by linarith) 4
  have hp : (30720:ℝ) ≤ (b:ℝ)^10 := by
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 32) hb' 10
    exact le_trans (by norm_num) h
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul
    (mul_le_mul_of_nonneg_left hc (by norm_num : (0:ℝ) ≤ 3))
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hl (by positivity)) (by positivity))
    (by positivity) (by positivity)) (by positivity)) ?_
  push_cast
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_right hp
    (by positivity : 0 ≤ (N:ℝ)*Y/(8*(b:ℝ)^20))).trans_eq ?_)
  · field_simp
    ring
  · field_simp

end BPSW.ArcCost

#check @BPSW.ArcCost.price
#print axioms BPSW.ArcCost.price
