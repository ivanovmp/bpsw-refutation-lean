import BPSW.PerronKernel

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.PerronSwap


open Complex MeasureTheory BPSW.PerronRect BPSW.PerronKernel

theorem swap (w : ℕ → ℂ) (l : ℕ → ℝ) (G : ℂ → ℂ) {c T : ℝ} (hc : 1 ≤ c) (ht : 0 ≤ T)
    (hs : Summable (fun n => ‖w n‖ * Real.exp (c*l n)))
    (he : ∀ t : ℝ, HasSum (fun n => w n * F (l n) (c+t*I)) (G (c+t*I))) :
    HasSum (fun n => w n * vert (F (l n)) c T) (vert G c T) := by
  let f (n : ℕ) (u : ℝ) := w n * F (l n) ((c:ℂ)+u*I)
  have hn (u : ℝ) : 1 ≤ ‖(c:ℂ)+u*I‖ := hc.trans (by simpa using re_le_norm ((c:ℂ)+u*I))
  have hcnt (n : ℕ) : Continuous (f n) := by
    unfold f F
    exact continuous_const.mul (Continuous.div (by fun_prop) (by fun_prop)
      (fun u => norm_pos_iff.mp (zero_lt_one.trans_le (hn u))))
  have hb (n : ℕ) (u : ℝ) : ‖f n u‖ ≤ ‖w n‖*Real.exp (c*l n) := by
    unfold f F
    rw [norm_mul,norm_div,Complex.norm_exp]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    simp only [Complex.mul_re,Complex.add_re,ofReal_re,ofReal_im,I_re,I_im,
      mul_zero,zero_mul,sub_zero,add_zero]
    exact div_le_self (Real.exp_pos _).le (hn u)
  have hT := neg_le_self ht
  let μ := volume.restrict (Set.Ioc (-T) T)
  have hi (n : ℕ) : Integrable (f n) μ :=
    ((hcnt n).intervalIntegrable (μ := volume) (-T) T).1
  have hsum : Summable fun n => ∫ u, ‖f n u‖ ∂μ := by
    refine (hs.mul_right |T - -T|).of_norm_bounded ?_
    intro n
    unfold μ
    rw [← intervalIntegral.integral_of_le hT]
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun u _ => ?_
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact hb n u
  have hh := hasSum_integral_of_summable_integral_norm hi hsum
  have hid : (fun u => ∑' n, f n u) = (fun u : ℝ => G (c+u*I)) :=
    funext fun u => (he u).tsum_eq
  rw [hid] at hh
  unfold vert
  rw [intervalIntegral.integral_of_le hT]
  refine hh.congr_fun ?_
  intro n
  unfold μ f
  rw [← intervalIntegral.integral_of_le hT,intervalIntegral.integral_const_mul]

end BPSW.PerronSwap

#check @BPSW.PerronSwap.swap
#print axioms BPSW.PerronSwap.swap
