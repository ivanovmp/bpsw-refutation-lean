import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option Elab.async false
set_option maxHeartbeats 850000

open MeasureTheory

namespace BPSW.PerronOrigin

private theorem arctan_le {x : ℝ} (hx : 0 ≤ x) : Real.arctan x ≤ x := by
  have hden : Continuous (fun t : ℝ => 1+t^2) := continuous_const.add (continuous_id.pow 2)
  have hc : Continuous (fun t : ℝ => (1+t^2)⁻¹) :=
    hden.inv₀ (fun t => (show 0 < 1+t^2 by positivity).ne')
  have he := intervalIntegral.integral_mono_on hx (hc.intervalIntegrable (μ := volume) 0 x) intervalIntegrable_const
    (fun t _ => inv_le_one_of_one_le₀ (by linarith only [sq_nonneg t]))
  rw [integral_inv_one_add_sq, Real.arctan_zero, sub_zero,
    intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one] at he
  exact he

theorem integral_eq {c T : ℝ} (hc : 0 < c) :
    (∫ u : ℝ in (-T)..T, ((c:ℂ)+(u:ℂ)*Complex.I)⁻¹) =
      (↑(2*Real.arctan (T/c)):ℂ) := by
  let f (u : ℝ) : ℂ := ((c:ℂ)+(u:ℂ)*Complex.I)⁻¹
  have hre (u : ℝ) : ((c:ℂ)+(u:ℂ)*Complex.I).re = c := by simp [Complex.mul_re]
  have him (u : ℝ) : ((c:ℂ)+(u:ℂ)*Complex.I).im = u := by simp [Complex.mul_im]
  have hden : Continuous (fun u : ℝ => (c:ℂ)+(u:ℂ)*Complex.I) :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hf : Continuous f := hden.inv₀
    (fun u hu => hc.ne' (by simpa only [hre, Complex.zero_re] using congrArg Complex.re hu))
  have hi := hf.intervalIntegrable (μ := volume) (-T) T
  have hRe (u : ℝ) : (f u).re = c / (c^2+u^2) := by
    unfold f
    rw [Complex.inv_re, Complex.normSq_apply, hre, him, pow_two, pow_two]
  let g (u : ℝ) : ℝ := -u/(c^2+u^2)
  have hIm (u : ℝ) : (f u).im = g u := by
    unfold f g
    rw [Complex.inv_im, Complex.normSq_apply, hre, him, pow_two, pow_two]
  change (∫ u : ℝ in (-T)..T, f u) = (↑(2*Real.arctan (T/c)):ℂ)
  apply Complex.ext
  · have hReInt := intervalIntegral.intervalIntegral_re hi
    change (∫ u : ℝ in (-T)..T, (f u).re) = (∫ u : ℝ in (-T)..T, f u).re at hReInt
    rw [← hReInt, Complex.ofReal_re]
    simp_rw [hRe]
    rw [integral_div_sq_add_sq, neg_div, Real.arctan_neg, sub_neg_eq_add]
    ring
  · have hImInt := intervalIntegral.intervalIntegral_im hi
    change (∫ u : ℝ in (-T)..T, (f u).im) = (∫ u : ℝ in (-T)..T, f u).im at hImInt
    rw [← hImInt, Complex.ofReal_im]
    simp_rw [hIm]
    have hOdd (u : ℝ) : g (-u) = -g u := by
      unfold g
      rw [neg_neg, neg_sq, neg_div, neg_neg]
    have hs : (∫ u : ℝ in (-T)..T, g (-u)) = ∫ u : ℝ in (-T)..T, g u := by
      simpa only [neg_neg] using intervalIntegral.integral_comp_neg (a := -T) (b := T) g
    simp_rw [hOdd, intervalIntegral.integral_neg] at hs
    linarith only [hs]

theorem bound {c T : ℝ} (hc : 0 < c) (hT : 0 < T) :
    ‖(∫ u : ℝ in (-T)..T, ((c:ℂ)+(u:ℂ)*Complex.I)⁻¹) - (Real.pi:ℂ)‖ ≤ 2*c/T := by
  rw [integral_eq hc, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have ht := Real.arctan_inv_of_pos (div_pos hc hT)
  rw [inv_div] at ht
  rw [ht, show 2*(Real.pi/2 - Real.arctan (c/T))-Real.pi = -(2*Real.arctan (c/T)) by ring,
    abs_neg, abs_of_nonneg (mul_nonneg (by norm_num) (Real.arctan_nonneg.mpr (div_nonneg hc.le hT.le)))]
  exact (mul_le_mul_of_nonneg_left (arctan_le (div_nonneg hc.le hT.le)) (by norm_num)).trans_eq
    (by rw [mul_div_assoc])

end BPSW.PerronOrigin

#check @BPSW.PerronOrigin.integral_eq
#check @BPSW.PerronOrigin.bound
#print axioms BPSW.PerronOrigin.integral_eq
#print axioms BPSW.PerronOrigin.bound