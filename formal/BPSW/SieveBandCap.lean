import BPSW.SieveWindow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option Elab.async false
set_option maxHeartbeats 600000

namespace BPSW.SieveBandCap

theorem bound {b D Z x Y j : ℕ} {L : ℝ} (hb : 3 ≤ b) (hy : 0 < Y) (hl : 0 ≤ L)
    (hu : L ≤ b) (hx : x ≤ b*Y) (hd : D ≤ b) (hz : Z ≤ b) (hj : 1 ≤ j)
    (hf : j.factorial ≤ b) :
    SieveWindow.cap D Z Y x j ((b^100)^j) L (1/(b:ℝ)^2) ≤ 1/(b:ℝ) := by
  let B : ℝ := b
  let w := L^2 / (Y : ℝ)
  let e := 1 / B^2
  let r := ((D : ℝ) / (((b^100)^j : ℕ) : ℝ)) ^ (1/8 : ℝ)
  have hB3 : 3 ≤ B := by change (3 : ℝ) ≤ (b : ℝ); exact_mod_cast hb
  have hB : 0 < B := by linarith
  have hB1 : 1 ≤ B := by linarith
  have hY : (0 : ℝ) < Y := Nat.cast_pos.mpr hy
  have hW : 0 ≤ w := div_nonneg (sq_nonneg _) hY.le
  have hR : 0 ≤ r := by dsimp only [r]; positivity
  have hX : (x : ℝ) / Y ≤ B := (div_le_iff₀ hY).mpr (by
    change (x : ℝ) ≤ (b : ℝ) * (Y : ℝ)
    exact_mod_cast hx)
  have hWX : w * (x : ℝ) ≤ B^3 := by
    calc
      _ = L^2 * ((x : ℝ)/Y) := by dsimp only [w]; ring
      _ ≤ B^2 * B := mul_le_mul (pow_le_pow_left₀ hl hu _) hX (by positivity) (sq_nonneg _)
      _ = _ := by ring
  have hPower : (w*(x : ℝ)*B^4)^j ≤ B^(7*j) := by
    calc
      _ ≤ (B^3*B^4)^j := pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_right hWX (by positivity)) j
      _ = _ := by rw [← pow_add, ← pow_mul]
  have hCoeff : 3 * (j.factorial : ℝ) * (Z : ℝ) ≤ B^3 := by
    have hhf : (j.factorial : ℝ) ≤ B := Nat.cast_le.mpr hf
    have hhz : (Z : ℝ) ≤ B := Nat.cast_le.mpr hz
    calc
      _ ≤ (B*B)*B := mul_le_mul (mul_le_mul hB3 hhf (Nat.cast_nonneg _) hB.le)
        hhz (Nat.cast_nonneg _) (mul_nonneg hB.le hB.le)
      _ = _ := by ring
  have hRatioInput : (D : ℝ) / (((b^100)^j : ℕ) : ℝ) ≤ 1/B^(96*j) := by
    rw [Nat.cast_pow, Nat.cast_pow, ← pow_mul]
    change (D : ℝ)/B^(100*j) ≤ 1/B^(96*j)
    apply (div_le_div_iff₀ (pow_pos hB _) (pow_pos hB _)).mpr
    calc
      _ ≤ B * B^(96*j) := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hd) (by positivity)
      _ = B^(96*j+1) := (pow_succ' _ _).symm
      _ ≤ 1 * B^(100*j) := by
        rw [one_mul]
        exact pow_le_pow_right₀ hB1 (by omega)
  have hRatio : r ≤ 1/B^(12*j) := by
    calc
      _ ≤ (1/B^(96*j))^(1/8 : ℝ) := Real.rpow_le_rpow (by positivity) hRatioInput (by norm_num)
      _ = _ := by
        rw [Real.div_rpow (by norm_num) (pow_nonneg hB.le _) _, Real.one_rpow,
          ← Real.rpow_natCast_mul hB.le]
        have he : ((96*j : ℕ) : ℝ) * (1/8) = ((12*j : ℕ) : ℝ) := by push_cast; ring
        rw [he, Real.rpow_natCast]
  have hE : e^2 = 1/B^4 := by
    dsimp only [e]
    rw [div_pow, one_pow, ← pow_mul]
  change (w^j * (j.factorial : ℝ) * (3*(x : ℝ)^j) / (e^j)^2) * (r*(Z : ℝ)) ≤ 1/B
  calc
    _ = (w*(x : ℝ)*B^4)^j * (3*(j.factorial : ℝ)*(Z : ℝ)) * r := by
      rw [← pow_mul e, Nat.mul_comm j 2, pow_mul e, hE, div_pow (1 : ℝ) (B^4) j, one_pow,
        div_div_eq_mul_div, div_one, mul_pow (w*(x : ℝ)) (B^4), mul_pow w (x : ℝ)]
      ring
    _ ≤ B^(7*j) * B^3 * (1/B^(12*j)) := by
      exact mul_le_mul (mul_le_mul hPower hCoeff (by positivity) (by positivity))
        hRatio hR (by positivity)
    _ ≤ _ := by
      rw [← pow_add, mul_one_div]
      apply (div_le_div_iff₀ (pow_pos hB _) hB).mpr
      rw [← pow_succ, one_mul]
      exact pow_le_pow_right₀ hB1 (by omega)

end BPSW.SieveBandCap

#check @BPSW.SieveBandCap.bound
#print axioms BPSW.SieveBandCap.bound
