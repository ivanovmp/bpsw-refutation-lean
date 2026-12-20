import BPSW.ArcLipschitz

set_option Elab.async false
set_option maxHeartbeats 850000

namespace BPSW.GramStep

noncomputable def a (t : ℝ) : ℂ := (ArcNode.e t-1)⁻¹

theorem distance {t : ℝ} (ht : |t| ≤ 1/2) : 4*|t| ≤ ‖ArcNode.e t-1‖ := by
  have he : ArcNode.e t = Complex.exp (Complex.I * (↑(2*Real.pi*t:ℝ):ℂ)) := by
    unfold ArcNode.e
    congr 1
    push_cast
    ring
  have hk : |2*Real.pi*t/2| = Real.pi*|t| := by
    rw [show 2*Real.pi*t/2 = Real.pi*t by ring, abs_mul, abs_of_pos Real.pi_pos]
  have hpi : |2*Real.pi*t/2| ≤ Real.pi/2 := by
    rw [hk, show Real.pi/2 = Real.pi*(1/2) by ring]
    exact mul_le_mul_of_nonneg_left ht Real.pi_pos.le
  have hs : 2*|t| ≤ |Real.sin (2*Real.pi*t/2)| := calc
    _ = 2/Real.pi * |2*Real.pi*t/2| := by
      rw [hk, ← mul_assoc, div_mul_cancel₀ _ Real.pi_pos.ne']
    _ ≤ _ := Real.mul_abs_le_abs_sin hpi
  rw [he, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul, abs_of_nonneg
    (by norm_num : (0:ℝ) ≤ 2)]
  calc
    _ = 2*(2*|t|) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hs (by norm_num)

private theorem lower {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1/2) : 4*t ≤ ‖ArcNode.e t-1‖ := by
  have hh : |t| ≤ 1/2 := by simpa only [abs_of_pos ht] using ht'
  simpa only [abs_of_pos ht] using distance hh

theorem norm_a {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1/2) : ‖a t‖ ≤ 1/(4*t) := by
  simpa only [a, norm_inv, one_div] using
    one_div_le_one_div_of_le (mul_pos (by norm_num) ht) (lower ht ht')

theorem difference {t s : ℝ} (ht : 0 < t) (hts : t ≤ s) (hs : s ≤ 1/2) :
    ‖a t-a s‖ ≤ 1/(2*t) - 1/(2*s) := by
  have hs₀ := ht.trans_le hts
  have ht' := hts.trans hs
  have hz : ArcNode.e t-1 ≠ 0 :=
    norm_pos_iff.mp ((mul_pos (by norm_num) ht).trans_le (lower ht ht'))
  have hz' : ArcNode.e s-1 ≠ 0 :=
    norm_pos_iff.mp ((mul_pos (by norm_num) hs₀).trans_le (lower hs₀ hs))
  have he : a t-a s = a t*(ArcNode.e s-ArcNode.e t)*a s := by
    unfold a
    field_simp [hz, hz']
    ring
  have hphase : ‖ArcNode.e s-ArcNode.e t‖ ≤ 8*(s-t) := by
    simpa only [abs_of_nonneg (sub_nonneg.mpr hts)] using ArcLipschitz.phase s t
  have hphase₀ : 0 ≤ 8*(s-t) := mul_nonneg (by norm_num) (sub_nonneg.mpr hts)
  rw [he, norm_mul, norm_mul]
  calc
    _ ≤ (1/(4*t))*(8*(s-t))*(1/(4*s)) :=
      mul_le_mul (mul_le_mul (norm_a ht ht') hphase (norm_nonneg _) (by positivity))
        (norm_a hs₀ hs) (norm_nonneg _) (mul_nonneg (by positivity) hphase₀)
    _ = _ := by
      field_simp [ht.ne', hs₀.ne']
      ring

end BPSW.GramStep

#check @BPSW.GramStep.distance
#check @BPSW.GramStep.norm_a
#check @BPSW.GramStep.difference
#print axioms BPSW.GramStep.distance
#print axioms BPSW.GramStep.norm_a
#print axioms BPSW.GramStep.difference