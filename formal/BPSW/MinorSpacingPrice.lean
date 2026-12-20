import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option Elab.async false
set_option exponentiation.threshold 12000

namespace BPSW.MinorSpacingPrice

theorem bound {b p Y C : ℕ} (hb : 2^28 ≤ b) (hp : b^900 < p) (hY : p < 2*Y)
    (hC : C^20 ≤ p) :
    (5*(b:ℝ)^192/Y)*(C:ℝ)*(8*(Y:ℝ)/p+1) ≤ 210/(b:ℝ)^258 := by
  have hb₁ : 1 ≤ b := (by decide : 1 ≤ 2^28).trans hb
  have hb' : 0 < (b:ℝ) := by exact_mod_cast (zero_lt_one.trans_le hb₁)
  have hp₀ : 0 < p := (Nat.zero_le _).trans_lt hp
  have hp' : 0 < (p:ℝ) := by exact_mod_cast hp₀
  have hY' : 0 < (Y:ℝ) := by exact_mod_cast (show 0 < Y by omega)
  have hCP : C*b^450 ≤ p := by
    by_cases h : C ≤ b^450
    · calc
        _ ≤ b^450*b^450 := Nat.mul_le_mul_right _ h
        _ = b^900 := (pow_add b 450 450).symm
        _ ≤ p := hp.le
    · have hbC : b^450 ≤ C := le_of_not_ge h
      have hC₁ : 1 ≤ C := (one_le_pow₀ hb₁).trans hbC
      calc
        _ ≤ C*C := Nat.mul_le_mul_left _ hbC
        _ = C^2 := (pow_two C).symm
        _ ≤ C^20 := pow_le_pow_right₀ hC₁ (by decide)
        _ ≤ p := hC
  have hratio : (C:ℝ)/p ≤ 1/(b:ℝ)^450 := by
    apply (div_le_div_iff₀ hp' (pow_pos hb' _)).mpr
    rw [one_mul]
    exact_mod_cast hCP
  have hone : (1:ℝ) ≤ 2*(Y:ℝ)/p := by
    apply (le_div_iff₀ hp').mpr
    rw [one_mul]
    exact_mod_cast hY.le
  have hcount : 8*(Y:ℝ)/p+1 ≤ 10*(Y:ℝ)/p := calc
    _ ≤ 8*(Y:ℝ)/p+2*(Y:ℝ)/p := add_le_add_right hone _
    _ = _ := by ring
  have hcancel : (b:ℝ)^192*(1/(b:ℝ)^450) = 1/(b:ℝ)^258 := by
    rw [show (b:ℝ)^450 = (b:ℝ)^192*(b:ℝ)^258 from pow_add _ 192 258,
      ← mul_div_assoc, mul_div_mul_left _ _ (pow_pos hb' _).ne']
  calc
    _ ≤ (5*(b:ℝ)^192/Y)*(C:ℝ)*(10*(Y:ℝ)/p) :=
      mul_le_mul_of_nonneg_left hcount (by positivity)
    _ = ((5*(b:ℝ)^192/Y)*(Y:ℝ))*(10*((C:ℝ)/p)) := by ring
    _ = 50*(b:ℝ)^192*((C:ℝ)/p) := by rw [div_mul_cancel₀ _ hY'.ne']; ring
    _ ≤ 50*(b:ℝ)^192*(1/(b:ℝ)^450) := mul_le_mul_of_nonneg_left hratio (by positivity)
    _ = 50/(b:ℝ)^258 := by rw [mul_assoc, hcancel, mul_one_div]
    _ ≤ _ := div_le_div_of_nonneg_right (by norm_num) (by positivity)

end BPSW.MinorSpacingPrice

#check @BPSW.MinorSpacingPrice.bound
#print axioms BPSW.MinorSpacingPrice.bound
