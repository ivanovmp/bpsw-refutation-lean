import BPSW.PerronMirror
import BPSW.PerronOrigin

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.PerronSharp


open Complex MeasureTheory BPSW.PerronRect BPSW.PerronKernel
variable {c T x : ℝ}

theorem negative (hc : 0 < c) (hT : 2*c ≤ T) (hx : x < 0) :
    ‖vert (F x) c T‖ ≤ 3*(Real.exp (c*x)/(T*|x|)) := by
  have ht : 0 < T := by linarith
  have hab : c ≤ 2*T := by linarith
  have hd : ∀ z : ℂ, c ≤ z.re → z.re ≤ 2*T → |z.im| ≤ T → DifferentiableAt ℂ (F x) z := by
    intro z hz _ _
    have hn : z ≠ 0 := by intro h; rw [h,Complex.zero_re] at hz; linarith
    unfold F
    exact DifferentiableAt.div (by fun_prop) (by fun_prop) hn
  have hh (t : ℝ) (he : |t| = T) :
      ‖hor (F x) c (2*T) t‖ ≤ Real.exp (c*x)/(T*|x|) :=
    (horiz hab ht he x).trans ((div_le_div_of_nonneg_right
      (PerronExp.negative hx) ht.le).trans_eq (by ring))
  have hv : ‖vert (F x) (2*T) T‖ ≤ Real.exp (c*x)/(T*|x|) := by
    refine (vertical (by positivity) ht.le x).trans ?_
    rw [div_mul_cancel₀ _ (by positivity)]
    exact PerronExp.remote hc hT hx
  have hd' := difference hab ht.le hd
  have hn := norm_sub_le (vert (F x) (2*T) T) (vert (F x) (2*T) T - vert (F x) c T)
  rw [sub_sub_cancel] at hn
  linarith only [hn,hv,hd',hh T (abs_of_pos ht),hh (-T) (by rw [abs_neg,abs_of_pos ht])]

theorem positive (hc : 0 < c) (hT : 2*c ≤ T) (hx : 0 < x) :
    ‖vert (F x) c T - 2*↑Real.pi‖ ≤ 13*(Real.exp (c*x)/(T*x)) := by
  have ht : 0 < T := by linarith
  let E := Real.exp (c*x)/(T*x)
  have he : c/T ≤ E := by
    unfold E
    rw [div_le_div_iff₀ ht (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right (Real.add_one_le_exp (c*x)) ht.le,ht]
  have hn : ‖vert (F (-x)) c T‖ ≤ 3*E := by
    have hh := negative hc hT (neg_lt_zero.mpr hx)
    rw [abs_neg,abs_of_pos hx] at hh
    refine hh.trans (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (Real.exp_le_exp.mpr ?_) (by positivity)) (by norm_num))
    nlinarith
  have hu := difference (F := D x) (neg_le_self hc.le) ht.le
    (fun z _ _ _ => diff x z)
  rw [PerronMirror.reflect hc,PerronMirror.split hc,PerronMirror.split hc] at hu
  let J := vert (fun z => z⁻¹) c T
  have h0 : ‖J-(Real.pi:ℂ)‖ ≤ 2*c/T := PerronOrigin.bound hc ht
  have hs : ‖vert (F x) c T - J - -(vert (F (-x)) c T - J)‖ ≤ 6*E := by
    refine hu.trans ?_
    have h₁ := PerronMirror.top hc ht (abs_of_pos ht) hx
    have h₂ := PerronMirror.top hc ht (show |-T| = T by rw [abs_neg,abs_of_pos ht]) hx
    rw [mul_div_assoc 2 c T] at h₁ h₂
    unfold E at *
    linarith only [h₁,h₂,he]
  have hst := norm_sub_le (vert (F x) c T - J - -(vert (F (-x)) c T - J))
    (vert (F (-x)) c T)
  have ht' := norm_add_le (vert (F x) c T - J - -(vert (F (-x)) c T - J) -
    vert (F (-x)) c T) ((J-↑Real.pi)+(J-↑Real.pi))
  rw [show (vert (F x) c T - J - -(vert (F (-x)) c T - J) - vert (F (-x)) c T)
    + ((J-↑Real.pi)+(J-↑Real.pi)) = vert (F x) c T - 2*↑Real.pi by ring] at ht'
  rw [mul_div_assoc 2 c T] at h0
  change _ ≤ 13*E
  linarith only [ht',hst,hn,hs,h0,he,norm_add_le (J-↑Real.pi) (J-↑Real.pi)]

theorem bound (hc : 0 < c) (hT : 2*c ≤ T) (hx : x ≠ 0) :
    ‖vert (F x) c T - (if 0 < x then (2:ℂ)*↑Real.pi else 0)‖ ≤
      13*(Real.exp (c*x)/(T*|x|)) := by
  rcases hx.lt_or_gt with h | h
  · rw [if_neg h.not_gt,sub_zero]
    have ht : 0 < T := by linarith
    exact (negative hc hT h).trans (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
  · rw [if_pos h,abs_of_pos h]
    exact positive hc hT h

end BPSW.PerronSharp

#check @BPSW.PerronSharp.negative
#check @BPSW.PerronSharp.positive
#check @BPSW.PerronSharp.bound
#print axioms BPSW.PerronSharp.negative
#print axioms BPSW.PerronSharp.positive
#print axioms BPSW.PerronSharp.bound
