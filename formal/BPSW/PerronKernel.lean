import BPSW.PerronRect
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.PerronKernel


open Complex MeasureTheory BPSW.PerronRect

noncomputable def F (x : ℝ) (z : ℂ) := Complex.exp (z*x) / z
noncomputable def D (x : ℝ) := dslope (fun z : ℂ => Complex.exp (z*x)) 0

variable {a b c t T : ℝ}

theorem horiz (hab : a ≤ b) (ht : 0 < T) (he : |t| = T) (x : ℝ) :
    ‖hor (F x) a b t‖ ≤ (∫ σ in a..b, Real.exp (σ*x))/T := by
  have hh (σ : ℝ) : T ≤ ‖(σ:ℂ)+t*I‖ := by
    simpa [he] using abs_im_le_norm ((σ:ℂ)+t*I)
  have hc : Continuous (fun σ : ℝ => F x (σ+t*I)) := by
    unfold F
    exact Continuous.div (by fun_prop) (by fun_prop)
      (fun σ => norm_pos_iff.mp (ht.trans_le (hh σ)))
  unfold hor
  rw [← intervalIntegral.integral_div]
  refine (intervalIntegral.norm_integral_le_integral_norm hab).trans
    (intervalIntegral.integral_mono_on hab (hc.norm.intervalIntegrable _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _) ?_)
  intro σ _
  unfold F
  rw [norm_div,Complex.norm_exp]
  simp only [Complex.mul_re,Complex.add_re,ofReal_re,ofReal_im,I_re,I_im,
    mul_zero,zero_mul,sub_zero,add_zero]
  exact div_le_div_of_nonneg_left (Real.exp_pos _).le ht (hh σ)

theorem vertical (hc : 0 < c) (ht : 0 ≤ T) (x : ℝ) :
    ‖vert (F x) c T‖ ≤ (Real.exp (c*x)/c)*(2*T) := by
  have he : |T - -T| = 2*T := by rw [sub_neg_eq_add,abs_of_nonneg (by positivity),two_mul]
  rw [← he]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro u _
  have hh : c ≤ ‖(c:ℂ)+u*I‖ := by simpa using re_le_norm ((c:ℂ)+u*I)
  unfold F
  rw [norm_div,Complex.norm_exp]
  simp only [Complex.mul_re,Complex.add_re,ofReal_re,ofReal_im,I_re,I_im,
    mul_zero,zero_mul,sub_zero,add_zero]
  exact div_le_div_of_nonneg_left (Real.exp_pos _).le hc hh

theorem regular (x : ℝ) {z : ℂ} (hz : z ≠ 0) : D x z = F x z - z⁻¹ := by
  rw [D,dslope_of_ne _ hz,slope_def_field,sub_zero,zero_mul,Complex.exp_zero,sub_div,one_div]
  rfl

theorem diff (x : ℝ) : Differentiable ℂ (D x) := by
  apply differentiableOn_univ.mp
  apply (Complex.differentiableOn_dslope (Filter.univ_mem : (Set.univ : Set ℂ) ∈ nhds (0:ℂ))).mpr
  exact Differentiable.differentiableOn (by fun_prop)

end BPSW.PerronKernel

#check @BPSW.PerronKernel.horiz
#check @BPSW.PerronKernel.vertical
#check @BPSW.PerronKernel.regular
#check @BPSW.PerronKernel.diff
#print axioms BPSW.PerronKernel.horiz
#print axioms BPSW.PerronKernel.vertical
#print axioms BPSW.PerronKernel.regular
#print axioms BPSW.PerronKernel.diff
