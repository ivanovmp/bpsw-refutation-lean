import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option Elab.async false
set_option maxRecDepth 8192

namespace BPSW.MinorResidualPrice

theorem low {b M : ℕ} (hb : 2^28 ≤ b) (hm : b < M^100)
    {A B F : ℝ} (hF : 0 ≤ F) (hA : A ≤ 1*F)
    (hB : B ≤ 8000*(2/(M:ℝ)^8000)*((8000*(b:ℝ))*F)) :
    A ≤ F*1 ∧ B*((b:ℝ)^62*1) ≤ F := by
  have hb' : (2:ℝ)^28 ≤ b := by exact_mod_cast hb
  have hb₁ : (1:ℝ) ≤ b := (by norm_num : (1:ℝ) ≤ (2:ℝ)^28).trans hb'
  have hconst : (128000000:ℝ) ≤ b := (by norm_num : (128000000:ℝ) ≤ (2:ℝ)^28).trans hb'
  have hM : 0 < M := Nat.pos_of_ne_zero (fun h => by subst M; simp at hm)
  have hM' : (0:ℝ) < M := by exact_mod_cast hM
  have hpow : (b:ℝ)^80 ≤ (M:ℝ)^8000 := calc
    _ ≤ ((M:ℝ)^100)^80 := pow_le_pow_left₀ (Nat.cast_nonneg b) (by exact_mod_cast hm.le) _
    _ = _ := (pow_mul (M:ℝ) 100 80).symm
  have hnum : 128000000*(b:ℝ)^63 ≤ (M:ℝ)^8000 := calc
    _ ≤ (b:ℝ)*(b:ℝ)^63 := mul_le_mul_of_nonneg_right hconst (by positivity)
    _ = (b:ℝ)^64 := (pow_succ' (b:ℝ) 63).symm
    _ ≤ (b:ℝ)^80 := pow_le_pow_right₀ hb₁ (by decide)
    _ ≤ _ := hpow
  have hratio : 128000000*(b:ℝ)^63/(M:ℝ)^8000 ≤ 1 :=
    (div_le_iff₀ (pow_pos hM' _)).mpr (by simpa only [one_mul] using hnum)
  refine ⟨by simpa only [one_mul, mul_one] using hA, ?_⟩
  calc
    _ ≤ (8000*(2/(M:ℝ)^8000)*((8000*(b:ℝ))*F))*((b:ℝ)^62*1) :=
      mul_le_mul_of_nonneg_right hB (by positivity)
    _ = (128000000*(b:ℝ)^63/(M:ℝ)^8000)*F := by
      rw [pow_succ' (b:ℝ) 62]
      ring
    _ ≤ 1*F := mul_le_mul_of_nonneg_right hratio hF
    _ = _ := one_mul F

theorem high {b : ℕ} (hb : 2^28 ≤ b)
    {A B F : ℝ} (hF : 0 ≤ F) (hA : A ≤ (15*(b:ℝ)^192)*F)
    (hB : B ≤ 8000*(210/(b:ℝ)^258)*((8000*(b:ℝ))*F)) :
    A ≤ F*(b:ℝ)^193 ∧ B*((b:ℝ)^62*(b:ℝ)^193) ≤ F := by
  have hb' : (2:ℝ)^28 ≤ b := by exact_mod_cast hb
  have hb₀ : (0:ℝ) < b := (by positivity : (0:ℝ) < (2:ℝ)^28).trans_le hb'
  have hb₁₅ : (15:ℝ) ≤ b := (by norm_num : (15:ℝ) ≤ (2:ℝ)^28).trans hb'
  have hconst : (13440000000:ℝ) ≤ (b:ℝ)^2 := calc
    _ ≤ ((2:ℝ)^28)^2 := by norm_num
    _ ≤ _ := pow_le_pow_left₀ (by positivity) hb' _
  have hnum : 13440000000*(b:ℝ)^256 ≤ (b:ℝ)^258 := calc
    _ ≤ (b:ℝ)^2*(b:ℝ)^256 := mul_le_mul_of_nonneg_right hconst (by positivity)
    _ = _ := (pow_add (b:ℝ) 2 256).symm
  have hratio : 13440000000*(b:ℝ)^256/(b:ℝ)^258 ≤ 1 :=
    (div_le_iff₀ (pow_pos hb₀ _)).mpr (by simpa only [one_mul] using hnum)
  constructor
  · calc
      _ ≤ (15*(b:ℝ)^192)*F := hA
      _ ≤ ((b:ℝ)*(b:ℝ)^192)*F := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hb₁₅ (by positivity)) hF
      _ = _ := by rw [← pow_succ', mul_comm]
  · calc
      _ ≤ (8000*(210/(b:ℝ)^258)*((8000*(b:ℝ))*F))*((b:ℝ)^62*(b:ℝ)^193) :=
        mul_le_mul_of_nonneg_right hB (by positivity)
      _ = (13440000000*(b:ℝ)^256/(b:ℝ)^258)*F := by
        rw [← pow_add (b:ℝ) 62 193, pow_succ' (b:ℝ) 255]
        ring
      _ ≤ 1*F := mul_le_mul_of_nonneg_right hratio hF
      _ = _ := one_mul F

end BPSW.MinorResidualPrice

#check @BPSW.MinorResidualPrice.low
#check @BPSW.MinorResidualPrice.high
#print axioms BPSW.MinorResidualPrice.low
#print axioms BPSW.MinorResidualPrice.high
