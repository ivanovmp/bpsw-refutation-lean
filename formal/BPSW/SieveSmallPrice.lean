import BPSW.SieveSmall
import Mathlib.Tactic.Linarith

set_option Elab.async false
set_option maxHeartbeats 650000

namespace BPSW.SieveSmallPrice

variable {W T D : ℕ} {r a b c : ℝ}

theorem ratio (hr : 1 ≤ r) (hw : r^32 ≤ W) (ht : W ≤ T) (hd : D^2 ≤ T) :
    ((D:ℝ)/T)^(1/8:ℝ) ≤ 1/r^2 := by
  have hp : 0 < r := by linarith
  have hi : r^32 ≤ T := hw.trans (Nat.cast_le.mpr ht)
  have hy : (0:ℝ) < T := (by positivity : 0 < r^32).trans_le hi
  have hD : (D:ℝ)^2 ≤ T := by exact_mod_cast hd
  have hq : (D:ℝ)/T ≤ 1/r^16 := by
    rw [div_le_div_iff₀ hy (by positivity),one_mul]
    apply (pow_le_pow_iff_left₀ (by positivity) hy.le (by decide : (2:ℕ) ≠ 0)).mp
    rw [mul_pow,← pow_mul,sq (T:ℝ)]
    exact mul_le_mul hD hi (by positivity) hy.le
  refine (Real.rpow_le_rpow (by positivity) hq (by norm_num : (0:ℝ) ≤ 1/8)).trans_eq ?_
  rw [Real.div_rpow (by norm_num) (by positivity),Real.one_rpow,← Real.rpow_natCast_mul hp.le,
    show ((16:ℕ):ℝ)*(1/8) = ((2:ℕ):ℝ) by norm_num,Real.rpow_natCast]

theorem bound (hr : 1 ≤ r) (hw : r^32 ≤ W) (ht : W ≤ T) (hu : T ≤ W^4) (hd : D^2 ≤ T)
    (ha : 0 ≤ a) (ha' : a ≤ r) (hb : b ≤ 2/(W:ℝ)^15) (hc : a*c ≤ r) :
    SieveSmall.cap D T b c a ≤ 3/r := by
  have hp : 0 < r := by linarith
  have h1 : r ≤ W := (le_self_pow₀ hr (by decide : (32:ℕ) ≠ 0)).trans hw
  have hW : (1:ℝ) ≤ W := hr.trans h1
  have hw' : (0:ℝ) < W := hp.trans_le h1
  have ht' : (T:ℝ) ≤ (W:ℝ)^4 := by exact_mod_cast hu
  have hd' : (D:ℝ) ≤ (W:ℝ)^4 := by
    exact_mod_cast ((show D ≤ D^2 by nlinarith).trans hd).trans hu
  have hf : (T:ℝ)^2 * (D:ℝ)^(1/8:ℝ) ≤ (W:ℝ)^12 := by
    have hh := (Real.rpow_le_rpow (by positivity) hd' (by norm_num : (0:ℝ) ≤ 1/8)).trans
      (Real.rpow_le_self_of_one_le (one_le_pow₀ hW) (by norm_num))
    exact (mul_le_mul (pow_le_pow_left₀ (by positivity) ht' 2) hh
      (by positivity) (by positivity)).trans_eq (by ring)
  have he : a*b ≤ (W:ℝ)*(2/(W:ℝ)^15) :=
    (mul_le_mul_of_nonneg_left hb ha).trans
      (mul_le_mul_of_nonneg_right (ha'.trans h1) (by positivity))
  unfold SieveSmall.cap
  rw [← mul_assoc, mul_assoc (_ ^ (1/8:ℝ)) a c]
  calc
    _ ≤ (W:ℝ)^12 * ((W:ℝ)*(2/(W:ℝ)^15)) + (1/r^2)*r := by
      exact add_le_add
        ((mul_le_mul_of_nonneg_left he (by positivity)).trans
          (mul_le_mul_of_nonneg_right hf (by positivity)))
        ((mul_le_mul_of_nonneg_left hc (by positivity)).trans
          (mul_le_mul_of_nonneg_right (ratio hr hw ht hd) hp.le))
    _ = 2/(W:ℝ)^2 + 1/r := by field_simp
    _ ≤ _ := by
      have hh := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2) hp
        (h1.trans (le_self_pow₀ hW (by decide : (2:ℕ) ≠ 0)))
      exact (add_le_add hh le_rfl).trans_eq (by ring)

end BPSW.SieveSmallPrice

#check @BPSW.SieveSmallPrice.ratio
#check @BPSW.SieveSmallPrice.bound
#print axioms BPSW.SieveSmallPrice.ratio
#print axioms BPSW.SieveSmallPrice.bound
