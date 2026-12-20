import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option Elab.async false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

namespace BPSW.ArcTwoCosts

theorem bound {q b P : ℕ} (hb : 32 ≤ b) (hq : q ≤ b^64) :
    (q:ℝ)^2 * ((1/(b:ℝ)^352)^2 * ((P:ℝ)*6000*(b:ℝ)^300) +
      (q:ℝ)^2 * ((1/(b:ℝ)^240)^2 * ((P:ℝ)*(b:ℝ)^6))) ≤
      (P:ℝ)/(560*(b:ℝ)^202) := by
  let B : ℝ := b
  have hb32 : 32 ≤ B := by dsimp [B]; exact_mod_cast hb
  have hb1 : 1 ≤ B := (by norm_num : (1:ℝ) ≤ 32).trans hb32
  have hB : 0 < B := zero_lt_one.trans_le hb1
  have hq' : (q:ℝ) ≤ B^64 := by dsimp [B]; exact_mod_cast hq
  have hq2 := pow_le_pow_left₀ (Nat.cast_nonneg q) hq' 2
  have h5 : 560*6001 ≤ B^5 := calc
    _ ≤ (32:ℝ)^5 := by norm_num
    _ ≤ _ := pow_le_pow_left₀ (by norm_num) hb32 5
  have hsmall : 6000/B^74 + 1/B^16 ≤ (1:ℝ)/560 := calc
    _ ≤ 6000/B^5 + 1/B^5 := add_le_add
      (div_le_div_of_nonneg_left (by norm_num) (pow_pos hB _)
        (pow_le_pow_right₀ hb1 (by decide)))
      (div_le_div_of_nonneg_left (by norm_num) (pow_pos hB _)
        (pow_le_pow_right₀ hb1 (by decide)))
    _ = 6001/B^5 := by rw [← add_div]; norm_num
    _ ≤ _ := by
      apply (div_le_div_iff₀ (pow_pos hB _) (by norm_num)).mpr
      simpa only [one_mul, mul_comm (6001:ℝ) 560] using h5
  change
    (q:ℝ)^2 * ((1/B^352)^2 * ((P:ℝ)*6000*B^300) +
      (q:ℝ)^2 * ((1/B^240)^2 * ((P:ℝ)*B^6))) ≤ (P:ℝ)/(560*B^202)
  calc
    _ ≤ (B^64)^2 * ((1/B^352)^2 * ((P:ℝ)*6000*B^300) +
        (B^64)^2 * ((1/B^240)^2 * ((P:ℝ)*B^6))) :=
      mul_le_mul hq2 (add_le_add le_rfl (mul_le_mul_of_nonneg_right hq2 (by positivity)))
        (by positivity) (by positivity)
    _ = ((P:ℝ)/B^202) * (6000/B^74 + 1/B^16) := by
      simp only [div_pow, one_pow, ← pow_mul]
      field_simp [hB.ne']
      ring
    _ ≤ ((P:ℝ)/B^202) * (1/560) := mul_le_mul_of_nonneg_left hsmall (by positivity)
    _ = _ := by field_simp [hB.ne']

end BPSW.ArcTwoCosts

#check @BPSW.ArcTwoCosts.bound
#print axioms BPSW.ArcTwoCosts.bound