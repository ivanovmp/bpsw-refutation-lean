import BPSW.GramLayerCost

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.GramStripPrice


theorem bound {b Y α m h : ℝ} (hb : 1 ≤ b) (hY : 0 < Y) (ha : 0 < α)
    (hlo : b^65 ≤ Y*α) (hhi : α*b^65 ≤ 1) (hm : b^64 ≤ m)
    (hm' : m*b^64 ≤ Y) (hh : h ≤ 2*b) :
    (2/α)*(8*Y*α)*((1+2*(100*b*Y*α)/m)*(2*(2/α+m*h))) ≤
      2^15*Y^2/b^63 := by
  have hb' : 0 < b := zero_lt_one.trans_le hb
  have hm0 : 0 < m := (pow_pos hb' 64).trans_le hm
  have h₁ : (2/α)*b^63 ≤ 2*Y := by
    rw [div_mul_eq_mul_div,div_le_iff₀ ha,mul_assoc]
    exact mul_le_mul_of_nonneg_left
      ((pow_le_pow_right₀ hb (by decide : 63 ≤ 65)).trans hlo) (by norm_num)
  have h₂ : m*h*b^63 ≤ 2*Y := calc
    _ ≤ m*(2*b)*b^63 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hh hm0.le) (pow_nonneg hb'.le _)
    _ = 2*(m*b^64) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hm' (by norm_num)
  have h₃ : 400*Y*b^64/m ≤ 400*Y := by
    rw [div_le_iff₀ hm0]
    exact mul_le_mul_of_nonneg_left hm (by positivity)
  have h₄ : 200*b*Y*α*h*b^63 ≤ 400*Y := calc
    _ ≤ 200*b*Y*α*(2*b)*b^63 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hh (by positivity)) (pow_nonneg hb'.le _)
    _ = 400*Y*(α*b^65) := by ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) hhi
  have hl : (2/α)*b^63 + m*h*b^63 + 400*Y*b^64/m + 200*b*Y*α*h*b^63 ≤ 1024*Y := by
    linarith only [h₁,h₂,h₃,h₄,hY]
  apply (le_div_iff₀ (pow_pos hb' _)).mpr
  calc
    _ = 32*Y*((2/α)*b^63 + m*h*b^63 + 400*Y*b^64/m + 200*b*Y*α*h*b^63) := by
      field_simp
      ring
    _ ≤ 32*Y*(1024*Y) := mul_le_mul_of_nonneg_left hl (by positivity)
    _ = _ := by ring

end BPSW.GramStripPrice

#check @BPSW.GramStripPrice.bound
#print axioms BPSW.GramStripPrice.bound
