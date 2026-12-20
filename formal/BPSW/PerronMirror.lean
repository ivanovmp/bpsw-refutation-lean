import BPSW.PerronKernel
import BPSW.PerronExp

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.PerronMirror


open Complex MeasureTheory BPSW.PerronRect BPSW.PerronKernel
variable {c t x T : ℝ}

theorem split (hc : 0 < c) (x T : ℝ) :
    vert (D x) c T = vert (F x) c T - vert (fun z => z⁻¹) c T := by
  have hn (u : ℝ) : (c:ℂ)+u*I ≠ 0 := by
    intro he
    exact hc.ne' (by simpa using congrArg Complex.re he)
  have hc' : Continuous (fun u : ℝ => F x (c+u*I)) :=
    by unfold F; exact Continuous.div (by fun_prop) (by fun_prop) hn
  have hi : Continuous (fun u : ℝ => ((c:ℂ)+u*I)⁻¹) := Continuous.inv₀ (by fun_prop) hn
  unfold vert
  rw [← intervalIntegral.integral_sub (hc'.intervalIntegrable _ _) (hi.intervalIntegrable _ _)]
  exact intervalIntegral.integral_congr fun u _ => regular x (hn u)

theorem reflect (hc : 0 < c) (x T : ℝ) :
    vert (D x) (-c) T = -vert (D (-x)) c T := by
  have he (u : ℝ) : D x ((↑(-c):ℂ)+u*I) = -D (-x) ((c:ℂ)+ ↑(-u)*I) := by
    let z := (c:ℂ)+ ↑(-u)*I
    have hz : z ≠ 0 := by
      intro hi
      exact hc.ne' (by simpa [z] using congrArg Complex.re hi)
    have h : (↑(-c):ℂ)+u*I = -z := by unfold z; push_cast; ring
    rw [h,regular _ (neg_ne_zero.mpr hz),regular _ hz]
    unfold F
    rw [Complex.ofReal_neg,neg_mul,mul_neg,div_neg,inv_neg]
    ring
  unfold vert
  simp_rw [he]
  rw [intervalIntegral.integral_neg]
  have h := intervalIntegral.integral_comp_neg (fun u : ℝ => D (-x) ((c:ℂ)+u*I))
    (a := -T) (b := T)
  rw [neg_neg] at h
  exact congrArg Neg.neg h

theorem top (hc : 0 < c) (ht : 0 < T) (he : |t| = T) (hx : 0 < x) :
    ‖hor (D x) (-c) c t‖ ≤ Real.exp (c*x)/(T*x) + 2*c/T := by
  have hn (σ : ℝ) : (σ:ℂ)+t*I ≠ 0 := by
    intro hz
    have : t = 0 := by simpa using congrArg Complex.im hz
    rw [this,abs_zero] at he
    exact ht.ne he
  have hf (w : ℝ) : Continuous (fun σ : ℝ => F w (σ+t*I)) :=
    by unfold F; exact Continuous.div (by fun_prop) (by fun_prop) hn
  have hid : hor (D x) (-c) c t = hor (F x) (-c) c t - hor (F 0) (-c) c t := by
    unfold hor
    rw [← intervalIntegral.integral_sub ((hf x).intervalIntegrable _ _) ((hf 0).intervalIntegrable _ _)]
    refine intervalIntegral.integral_congr fun σ _ => ?_
    simp [regular _ (hn σ),F]
  rw [hid]
  have hab : -c ≤ c := by linarith
  refine (norm_sub_le _ _).trans (add_le_add ((horiz hab ht he x).trans ?_)
    ((horiz hab ht he 0).trans_eq ?_))
  · exact (div_le_div_of_nonneg_right (PerronExp.positive hx) ht.le).trans_eq (by ring)
  · simp
    ring

end BPSW.PerronMirror

#check @BPSW.PerronMirror.split
#check @BPSW.PerronMirror.reflect
#check @BPSW.PerronMirror.top
#print axioms BPSW.PerronMirror.split
#print axioms BPSW.PerronMirror.reflect
#print axioms BPSW.PerronMirror.top
