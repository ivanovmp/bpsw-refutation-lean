import BPSW.PairFiber

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.PairPrice


variable {N Y J b : ℕ}

theorem price (hb : 32 ≤ b) (hY : 0 < Y) (hj : J = 2*N/Y) (hh : Real.log J ≤ b) :
    4*(Y:ℝ)^2/↑(b^24:ℕ) * (((b:ℝ)^4)^2 * (2*J*(1+Real.log J)^4)) ≤
      (N:ℝ)*Y/(b:ℝ)^10 / 2 := by
  have hb' : (32:ℝ) ≤ b := by exact_mod_cast hb
  have hb0 : (0:ℝ) < b := by linarith
  have hu : (J:ℝ) * Y ≤ 2*(N:ℝ) := by
    exact_mod_cast (show J*Y ≤ 2*N by rw [hj]; exact Nat.div_mul_le_self _ _)
  have hc : 0 ≤ Real.log J := by
    by_cases h : J = 0
    · simp [h]
    exact Real.log_nonneg (by exact_mod_cast (show 1 ≤ J by omega))
  have hl := pow_le_pow_left₀ (by positivity : 0 ≤ 1+Real.log J)
    (show 1+Real.log J ≤ 2*(b:ℝ) by linarith) 4
  have hx : (512:ℝ) ≤ (b:ℝ)^2 := by nlinarith only [hb']
  rw [Nat.cast_pow]
  calc
    _ ≤ 4*(Y:ℝ)^2/(b:ℝ)^24 * (((b:ℝ)^4)^2 * (2*J*(2*(b:ℝ))^4)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hl (by positivity)) (by positivity)) (by positivity)
    _ = (J* (Y:ℝ)) * (128*Y/(b:ℝ)^12) := by field_simp; ring
    _ ≤ (2*(N:ℝ)) * (128*Y/(b:ℝ)^12) := mul_le_mul_of_nonneg_right hu (by positivity)
    _ = 512 * ((N:ℝ)*Y/(2*(b:ℝ)^12)) := by ring
    _ ≤ (b:ℝ)^2 * ((N:ℝ)*Y/(2*(b:ℝ)^12)) := mul_le_mul_of_nonneg_right hx (by positivity)
    _ = _ := by field_simp

end BPSW.PairPrice

#check @BPSW.PairPrice.price
#print axioms BPSW.PairPrice.price
