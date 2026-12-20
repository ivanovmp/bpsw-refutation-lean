import BPSW.SlotTelescoping
import Mathlib.Algebra.Order.Ring.Abs

set_option Elab.async false
set_option maxHeartbeats 650000

namespace BPSW.FreezeNorm

noncomputable def a (h : ℝ) (m j : ℕ) :=
  h^(j+1) * SlotTelescoping.norm m (j+1)

noncomputable def C (n : ℕ) : ℝ :=
  (n.factorial:ℝ) * (↑(n+1:ℕ):ℝ) * (2:ℝ)^n

theorem C_pos (n : ℕ) : 0 < C n := by
  unfold C
  positivity

theorem formula (h : ℝ) (m j : ℕ) :
    a h m j = (j.factorial:ℝ) * (h / Real.log m)^(j+1) := by
  rw [a, SlotTelescoping.norm, Nat.add_sub_cancel, div_pow]
  ring

private theorem ratio_bounds {h : ℝ} {m : ℕ} (hh : 0 < h) (hm : h/2 ≤ Real.log m) :
    0 ≤ h / Real.log m ∧ h / Real.log m ≤ 2 := by
  have hp := (half_pos hh).trans_le hm
  exact ⟨div_nonneg hh.le hp.le, (div_le_iff₀ hp).mpr (by linarith only [hm])⟩

theorem bound {h : ℝ} {m j n : ℕ} (hh : 0 < h) (hm : h/2 ≤ Real.log m) (hj : j+1 ≤ n) :
    |a h m j| ≤ C n := by
  obtain ⟨h0, h2⟩ := ratio_bounds hh hm
  have hFact : (j.factorial:ℝ) ≤ n.factorial :=
    Nat.cast_le.mpr (Nat.factorial_le (by omega))
  have hPow : (h / Real.log m)^(j+1) ≤ (2:ℝ)^n :=
    (pow_le_pow_left₀ h0 h2 _).trans (pow_le_pow_right₀ (by norm_num) hj)
  have hn : (1:ℝ) ≤ (↑(n+1:ℕ):ℝ) := by exact_mod_cast (show 1 ≤ n+1 by omega)
  rw [formula, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg h0 _))]
  calc
    _ ≤ (n.factorial:ℝ) * (2:ℝ)^n :=
      mul_le_mul hFact hPow (pow_nonneg h0 _) (Nat.cast_nonneg _)
    _ = (n.factorial:ℝ) * 1 * (2:ℝ)^n := by rw [mul_one]
    _ ≤ C n := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg _)) (by positivity)

theorem lip {h : ℝ} {m t j n : ℕ} (hh : 0 < h) (hm : h/2 ≤ Real.log m)
    (ht : Real.log m ≤ Real.log t) (hj : j+1 ≤ n) :
    |a h m j - a h t j| ≤ C n * ((Real.log t - Real.log m)/Real.log t) := by
  let x := h / Real.log m
  let y := h / Real.log t
  let d := (Real.log t - Real.log m) / Real.log t
  have hmpos : 0 < Real.log m := (half_pos hh).trans_le hm
  have htpos : 0 < Real.log t := hmpos.trans_le ht
  have hd : 0 ≤ d := div_nonneg (sub_nonneg.mpr ht) htpos.le
  obtain ⟨hx0, hx2⟩ := ratio_bounds hh hm
  obtain ⟨hy0, hy2⟩ := ratio_bounds hh (hm.trans ht)
  have he : x - y = x*d := by
    unfold x y d
    field_simp [hmpos.ne', htpos.ne']
  have hdiff : |x - y| ≤ (2:ℝ)*d := by
    rw [he, abs_of_nonneg (mul_nonneg hx0 hd)]
    exact mul_le_mul_of_nonneg_right hx2 hd
  have hmax : max |x| |y| ≤ (2:ℝ) := max_le
    ((abs_of_nonneg hx0).trans_le hx2) ((abs_of_nonneg hy0).trans_le hy2)
  have hmax0 : 0 ≤ max |x| |y| := (abs_nonneg x).trans (le_max_left _ _)
  have hpow : |x^(j+1) - y^(j+1)| ≤ (↑(j+1:ℕ):ℝ) * (2:ℝ)^(j+1) * d := calc
    _ ≤ |x-y| * (↑(j+1:ℕ):ℝ) * max |x| |y| ^ j := by
      simpa only [Nat.add_sub_cancel] using abs_pow_sub_pow_le x y (j+1)
    _ ≤ ((2:ℝ)*d) * (↑(j+1:ℕ):ℝ) * (2:ℝ)^j :=
      mul_le_mul (mul_le_mul_of_nonneg_right hdiff (Nat.cast_nonneg _))
        (pow_le_pow_left₀ hmax0 hmax j) (pow_nonneg hmax0 _) (by positivity)
    _ = _ := by rw [pow_succ]; ring
  have hF : (j.factorial:ℝ) ≤ n.factorial :=
    Nat.cast_le.mpr (Nat.factorial_le (by omega))
  have hj' : (↑(j+1:ℕ):ℝ) ≤ (↑(n+1:ℕ):ℝ) := Nat.cast_le.mpr (hj.trans (Nat.le_succ _))
  have h2 : (2:ℝ)^(j+1) ≤ (2:ℝ)^n := pow_le_pow_right₀ (by norm_num) hj
  rw [formula, formula, ← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) j.factorial)]
  change (j.factorial:ℝ) * |x^(j+1) - y^(j+1)| ≤ C n * d
  calc
    _ ≤ (j.factorial:ℝ) * ((↑(j+1:ℕ):ℝ) * (2:ℝ)^(j+1) * d) :=
      mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _)
    _ = (j.factorial:ℝ) * (↑(j+1:ℕ):ℝ) * (2:ℝ)^(j+1) * d := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul (mul_le_mul hF hj' (Nat.cast_nonneg _) (Nat.cast_nonneg _)) h2
        (by positivity) (by positivity)) hd

end BPSW.FreezeNorm

#check @BPSW.FreezeNorm.C_pos
#check @BPSW.FreezeNorm.formula
#check @BPSW.FreezeNorm.bound
#check @BPSW.FreezeNorm.lip
#print axioms BPSW.FreezeNorm.C_pos
#print axioms BPSW.FreezeNorm.formula
#print axioms BPSW.FreezeNorm.bound
#print axioms BPSW.FreezeNorm.lip
