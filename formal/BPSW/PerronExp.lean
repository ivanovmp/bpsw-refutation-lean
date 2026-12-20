import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option Elab.async false
set_option maxHeartbeats 850000

namespace BPSW.PerronExp

private theorem integral_eq {a b x : ℝ} (hx : x ≠ 0) :
    (∫ σ in a..b, Real.exp (σ*x)) = (Real.exp (b*x) - Real.exp (a*x))/x := by
  rw [intervalIntegral.integral_comp_mul_right Real.exp hx, integral_exp, smul_eq_mul, div_eq_inv_mul]

theorem positive {a b x : ℝ} (hx : 0 < x) :
    (∫ σ in a..b, Real.exp (σ*x)) ≤ Real.exp (b*x)/x := by
  rw [integral_eq hx.ne']
  exact div_le_div_of_nonneg_right (sub_le_self _ (Real.exp_pos _).le) hx.le

theorem negative {a b x : ℝ} (hx : x < 0) :
    (∫ σ in a..b, Real.exp (σ*x)) ≤ Real.exp (a*x)/|x| := by
  rw [integral_eq hx.ne, abs_of_neg hx]
  have he : (Real.exp (b*x) - Real.exp (a*x))/x = (Real.exp (a*x) - Real.exp (b*x))/(-x) := by
    rw [div_neg, ← neg_div, neg_sub]
  rw [he]
  exact div_le_div_of_nonneg_right (sub_le_self _ (Real.exp_pos _).le) (neg_nonneg.mpr hx.le)

theorem remote {c T x : ℝ} (hc : 0 < c) (hT : 2*c ≤ T) (hx : x < 0) :
    Real.exp ((2*T)*x) ≤ Real.exp (c*x)/(T*|x|) := by
  have hT₀ : 0 < T := by linarith only [hc, hT]
  have hx₀ : 0 < |x| := abs_pos.mpr hx.ne
  have hh : T*|x| ≤ Real.exp ((c-2*T)*x) := calc
    _ ≤ (2*T-c)*|x| := mul_le_mul_of_nonneg_right (by linarith only [hc, hT]) hx₀.le
    _ = (c-2*T)*x := by rw [abs_of_neg hx]; ring
    _ ≤ _ := by linarith only [Real.add_one_le_exp ((c-2*T)*x)]
  apply (le_div_iff₀ (mul_pos hT₀ hx₀)).mpr
  calc
    _ ≤ Real.exp ((2*T)*x)*Real.exp ((c-2*T)*x) := mul_le_mul_of_nonneg_left hh (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

end BPSW.PerronExp

#check @BPSW.PerronExp.positive
#check @BPSW.PerronExp.negative
#check @BPSW.PerronExp.remote
#print axioms BPSW.PerronExp.positive
#print axioms BPSW.PerronExp.negative
#print axioms BPSW.PerronExp.remote