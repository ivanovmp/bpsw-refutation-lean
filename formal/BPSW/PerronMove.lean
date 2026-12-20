import BPSW.PerronRight

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.PerronMove


open Complex BPSW.PerronRight BPSW.PerronDistance BPSW.PerronRect BPSW.PerronKernel

def Box (B : ℂ → ℂ) (a c T M : ℝ) : Prop :=
  ∀ z : ℂ, a ≤ z.re → z.re ≤ c → |z.im| ≤ T →
    DifferentiableAt ℂ B z ∧ ‖B z‖ ≤ M

theorem bound {a c T M L R : ℝ} {B : ℂ → ℂ} {y : ℕ}
    (h : Box B a c T M) (ha : 1/2 ≤ a) (hc : a ≤ c) (hw : c-a ≤ 1) (ht : 0 < T)
    (hm : 0 ≤ M) (hy : 1 ≤ point y) (hl : Real.exp (a*Real.log (point y)) ≤ L)
    (hr : Real.exp (c*Real.log (point y)) ≤ R) :
    ‖vert (line B y) c T‖ ≤ 2*(M*R/T) + (M*L*2)*(2*T) := by
  have hd (z : ℂ) (hz : a ≤ z.re) (hz' : z.re ≤ c) (hi : |z.im| ≤ T) :
      DifferentiableAt ℂ (line B y) z := by
    have hn : z ≠ 0 := by intro he; rw [he,zero_re] at hz; linarith
    exact (h z hz hz' hi).1.mul (DifferentiableAt.div (by fun_prop) (by fun_prop) hn)
  have he (z : ℂ) (hz : a ≤ z.re) (hz' : z.re ≤ c) (hi : |z.im| ≤ T) :
      ‖line B y z‖ ≤ M*Real.exp (z.re*Real.log (point y))/‖z‖ := by
    unfold line F
    rw [norm_mul,norm_div,norm_exp,Complex.mul_re,ofReal_im,ofReal_re,mul_zero,
      sub_zero,← mul_div_assoc]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (h z hz hz' hi).2 (Real.exp_pos _).le) (norm_nonneg _)
  have hR := (Real.exp_pos _).le.trans hr
  have hL := (Real.exp_pos _).le.trans hl
  have hh (t : ℝ) (heq : |t| = T) : ‖hor (line B y) a c t‖ ≤ M*R/T := by
    unfold hor
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := M*R/T) ?_).trans ?_
    · intro σ hσ
      rw [Set.uIoc_of_le hc] at hσ
      have hh := he ((σ:ℂ)+t*I) (by simpa using hσ.1.le) (by simpa using hσ.2)
        (by simpa using heq.le)
      rw [show ((σ:ℂ)+t*I).re = σ by simp] at hh
      refine hh.trans (div_le_div₀ (by positivity) ?_ ht ?_)
      · exact mul_le_mul_of_nonneg_left ((Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_right hσ.2 (Real.log_nonneg hy))).trans hr) hm
      · simpa [heq] using abs_im_le_norm ((σ:ℂ)+t*I)
    · rw [abs_of_nonneg (sub_nonneg.mpr hc)]
      exact mul_le_of_le_one_right (by positivity) hw
  have hv : ‖vert (line B y) a T‖ ≤ (M*L*2)*(2*T) := by
    rw [show 2*T = |T - -T| by rw [sub_neg_eq_add,abs_of_nonneg (by positivity),two_mul]]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro t ht'
    rw [Set.uIoc_of_le (neg_le_self ht.le)] at ht'
    have hh := he ((a:ℂ)+t*I) (by simp) (by simpa using hc)
      (by simpa using abs_le.mpr ⟨ht'.1.le,ht'.2⟩)
    rw [show ((a:ℂ)+t*I).re = a by simp] at hh
    refine hh.trans ((div_le_div₀ (by positivity : 0 ≤ M*L)
      (mul_le_mul_of_nonneg_left hl hm) (by norm_num : (0:ℝ) < 1/2) ?_).trans_eq (by ring))
    exact ha.trans (by simpa using re_le_norm ((a:ℂ)+t*I))
  have hs := difference hc ht.le hd
  have hu := norm_add_le (vert (line B y) c T - vert (line B y) a T) (vert (line B y) a T)
  rw [sub_add_cancel] at hu
  linarith only [hs,hv,hu,hh T (abs_of_pos ht),hh (-T) (by rw [abs_neg,abs_of_pos ht])]

end BPSW.PerronMove

#check @BPSW.PerronMove.bound
#print axioms BPSW.PerronMove.bound
