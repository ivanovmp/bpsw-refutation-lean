import BPSW.CleanPackage

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical
open BPSW.SieveDyadic

namespace BPSW.NumberWindow

variable {X w r p u y n : ℕ}

theorem range (hp : (2:ℕ)^(1000*p) ≤ X) (hr : 300 ≤ r) (hu : 0 < X)
    (hx : X^100 ≤ 2^r) :
    1000*Real.log (↑(2^p:ℕ):ℝ) ≤ Real.log X ∧
    100*Real.log 2 ≤ Real.log (↑(2^r:ℕ):ℝ)/3 ∧
    100*Real.log X ≤ Real.log (↑(2^r:ℕ):ℝ) := by
  have hb := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have he := Real.log_le_log (by positivity : (0:ℝ) < 2^(1000*p))
    (by exact_mod_cast hp : (2:ℝ)^(1000*p) ≤ X)
  have ht := Real.log_le_log (by positivity : (0:ℝ) < (X:ℝ)^100)
    (by exact_mod_cast hx : (X:ℝ)^100 ≤ (2:ℝ)^r)
  rw [Real.log_pow,Nat.cast_mul,Nat.cast_ofNat] at he
  rw [Real.log_pow,Nat.cast_ofNat] at ht
  push_cast
  rw [Real.log_pow,Real.log_pow]
  rw [Real.log_pow] at ht
  refine ⟨by linarith only [he],?_,ht⟩
  linarith only [mul_le_mul_of_nonneg_right
    (by exact_mod_cast hr : (300:ℝ) ≤ r) hb.le]

theorem cover (hx : 2 ≤ X) (hw : (3*(w+r)+1)^200 ≤ X) :
    23*Real.log ((2:ℝ)^w*(↑(2^r:ℕ):ℝ))/(10*Real.log X)+1 ≤ (X:ℝ)^(1/200:ℝ) := by
  have hh : (2:ℝ) ≤ X := by exact_mod_cast hx
  have hl := Real.log_pos (by linarith : (1:ℝ) < X)
  have he := Real.log_le_log (by norm_num) hh
  have ht := Real.pow_rpow_inv_natCast (x := 3*(↑(w+r:ℕ):ℝ)+1) (n := 200)
    (by positivity) (by decide)
  norm_num only [Nat.cast_ofNat,← one_div] at ht
  apply le_trans _ (Real.rpow_le_rpow (by positivity : 0 ≤ (3*(↑(w+r:ℕ):ℝ)+1)^200)
    (by exact_mod_cast hw : (3*(↑(w+r:ℕ):ℝ)+1)^200 ≤ (X:ℝ)) (by norm_num))
  rw [ht,Nat.cast_pow,Nat.cast_ofNat,← pow_add,Real.log_pow,add_le_add_iff_right,
    div_le_iff₀ (by positivity)]
  have hh' := mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α := ℝ) (w+r))
  linarith only [hh',mul_nonneg (Nat.cast_nonneg (α := ℝ) (w+r)) hl.le]

theorem big (hw : 4*y ≤ w+r) :
    (↑(2^y:ℕ):ℝ)^4 ≤ 2^w * (↑(2^r:ℕ):ℝ) := by
  push_cast
  rw [← pow_mul,← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

end BPSW.NumberWindow

#check @BPSW.NumberWindow.range
#check @BPSW.NumberWindow.cover
#check @BPSW.NumberWindow.big
#print axioms BPSW.NumberWindow.range
#print axioms BPSW.NumberWindow.cover
#print axioms BPSW.NumberWindow.big
