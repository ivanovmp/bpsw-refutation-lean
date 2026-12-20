import BPSW.TwistDisk
import Mathlib.NumberTheory.LSeries.RiemannZeta

set_option Elab.async false
set_option maxHeartbeats 850000

namespace BPSW.TwistNear

theorem lower {a t ε : ℝ} (ha : 0 < a) (ht : 2*a ≤ |t|) (hε : a+|t| < ε)
    (hr : ∀ z : ℂ, 0 < ‖z-1‖ → ‖z-1‖ < ε →
      riemannZeta z ≠ 0 ∧ ‖(z-1)*logDeriv riemannZeta z + 1‖ ≤ 1/100) :
    -(21/100) ≤ SieveZero.score (TwistDisk.shift riemannZeta t) a := by
  let z := SieveZero.center a+(t:ℂ)*Complex.I
  let w := z-1
  let g := logDeriv riemannZeta z
  have hw : w = (a:ℂ)+(t:ℂ)*Complex.I := by unfold w z SieveZero.center; ring
  have hre : w.re = a := by simp [hw, Complex.add_re, Complex.mul_re]
  have him : w.im = t := by simp [hw, Complex.add_im, Complex.mul_im]
  have hnlo : a ≤ ‖w‖ := by simpa only [hre] using Complex.re_le_norm w
  have hnhi : ‖w‖ ≤ a+|t| := calc
    _ ≤ ‖(a:ℂ)‖ + ‖(t:ℂ)*Complex.I‖ := by rw [hw]; exact norm_add_le _ _
    _ = _ := by simp [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha]
  have hpos := ha.trans_le hnlo
  have hne : w ≠ 0 := norm_pos_iff.mp hpos
  have hd : DifferentiableAt ℂ riemannZeta z := differentiableAt_riemannZeta (sub_ne_zero.mp hne)
  have he : ‖w*g+1‖ ≤ 1/100 := (hr z hpos (hnhi.trans_lt hε)).2
  have hprod : ‖g+w⁻¹‖ * ‖w‖ ≤ 1/100 := by
    rw [← norm_mul, add_mul, inv_mul_cancel₀ hne, mul_comm g w]
    exact he
  have hErrNorm : a * ‖g+w⁻¹‖ ≤ 1/100 := by
    rw [mul_comm a]
    exact (mul_le_mul_of_nonneg_left hnlo (norm_nonneg _)).trans hprod
  have hErr : -(1/100) ≤ a*(g+w⁻¹).re := by
    have hh := Complex.re_le_norm (-(g+w⁻¹))
    rw [Complex.neg_re, norm_neg] at hh
    linarith only [mul_le_mul_of_nonneg_left hh ha.le, hErrNorm]
  have htSq : 4*a^2 ≤ t^2 := by
    have hh := pow_le_pow_left₀ (show 0 ≤ 2*a by positivity) ht 2
    rw [mul_pow, sq_abs] at hh
    norm_num at hh
    exact hh
  have hsq : Complex.normSq w = a^2+t^2 := by
    rw [Complex.normSq_apply, hre, him]
    ring
  have hmain : a*(w⁻¹).re ≤ 1/5 := by
    rw [Complex.inv_re, hre, hsq, ← mul_div_assoc]
    have hden : 0 < a^2+t^2 := add_pos_of_pos_of_nonneg (pow_pos ha _) (sq_nonneg _)
    apply (div_le_iff₀ hden).mpr
    nlinarith only [htSq]
  have hscore : SieveZero.score (TwistDisk.shift riemannZeta t) a = a*g.re :=
    TwistDisk.score _ _ _ hd
  rw [hscore]
  rw [Complex.add_re, mul_add] at hErr
  linarith only [hErr, hmain]

end BPSW.TwistNear

#check @BPSW.TwistNear.lower
#print axioms BPSW.TwistNear.lower