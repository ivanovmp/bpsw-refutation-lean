import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

namespace BPSW.PerronPrice

private theorem powers {B : ℝ} (hb : 2 ≤ B) :
    384*B^704+72*B^304+9984*B^701+79872*B^702+480*B^300 ≤ B^758 := by
  have hb₁ : 1 ≤ B := (by norm_num : (1:ℝ) ≤ 2).trans hb
  have hB : 0 ≤ B := zero_le_one.trans hb₁
  have h₁ : B^304 ≤ B^704 := pow_le_pow_right₀ hb₁ (by decide)
  have h₂ : B^701 ≤ B^704 := pow_le_pow_right₀ hb₁ (by decide)
  have h₃ : B^702 ≤ B^704 := pow_le_pow_right₀ hb₁ (by decide)
  have h₄ : B^300 ≤ B^704 := pow_le_pow_right₀ hb₁ (by decide)
  have hC : (90792:ℝ) ≤ B^20 :=
    (by norm_num : (90792:ℝ) ≤ (2:ℝ)^20).trans (pow_le_pow_left₀ (by norm_num) hb _)
  calc
    _ ≤ 384*B^704+72*B^704+9984*B^704+79872*B^704+480*B^704 :=
      add_le_add (add_le_add (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left h₁ (by norm_num)))
        (mul_le_mul_of_nonneg_left h₂ (by norm_num))) (mul_le_mul_of_nonneg_left h₃ (by norm_num)))
        (mul_le_mul_of_nonneg_left h₄ (by norm_num))
    _ = 90792*B^704 := by ring
    _ ≤ B^20*B^704 := mul_le_mul_of_nonneg_right hC (pow_nonneg hB _)
    _ = B^(20+704) := (pow_add _ _ _).symm
    _ ≤ _ := pow_le_pow_right₀ hb₁ (by decide)

theorem bound {b H : ℕ} (hb : 2 ≤ b) :
    let T := (b:ℝ)^300
    2*(2*(3*(b:ℝ)^4*32*H/T) +
        (3*(b:ℝ)^4*(3*H/(b:ℝ)^1000)*2)*(2*T) +
        ((26*(32*(H:ℝ))/T)*(6*b) + (4*(b:ℝ)*(104*(3*(H:ℝ))/T))*(32*b) +
          12*T*(20*H/(b:ℝ)^1000))) ≤ (H:ℝ)/(b:ℝ)^242 := by
  let B : ℝ := b
  let T := B^300
  have hb₂ : 2 ≤ B := by dsimp [B]; exact_mod_cast hb
  have hB : 0 < B := (by norm_num : (0:ℝ) < 2).trans_le hb₂
  have hR : ((H:ℝ)/B^242)*B^1000 = (H:ℝ)*B^758 := by
    rw [show B^1000 = B^242*B^758 from pow_add B 242 758,
      ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ hB.ne')]
  change
    2*(2*(3*B^4*32*H/T) + (3*B^4*(3*H/B^1000)*2)*(2*T) +
        ((26*(32*(H:ℝ))/T)*(6*B) + (4*B*(104*(3*(H:ℝ))/T))*(32*B) +
          12*T*(20*H/B^1000))) ≤ (H:ℝ)/B^242
  apply le_of_mul_le_mul_right _ (pow_pos hB 1000)
  rw [hR]
  calc
    _ = (H:ℝ)*(384*B^704+72*B^304+9984*B^701+79872*B^702+480*B^300) := by
      dsimp only [T]
      field_simp [hB.ne']
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (powers hb₂) (Nat.cast_nonneg _)

end BPSW.PerronPrice

#check @BPSW.PerronPrice.bound
#print axioms BPSW.PerronPrice.bound