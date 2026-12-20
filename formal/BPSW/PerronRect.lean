import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Tactic.LinearCombination

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.PerronRect


open Complex Set

noncomputable def vert (F : ℂ → ℂ) (c T : ℝ) :=
  ∫ u : ℝ in (-T)..T, F (c+u*I)

noncomputable def hor (F : ℂ → ℂ) (a b t : ℝ) :=
  ∫ σ : ℝ in a..b, F (σ+t*I)

variable {a b T : ℝ} {F : ℂ → ℂ}

theorem boundary (hab : a ≤ b) (ht : 0 ≤ T)
    (hd : ∀ z : ℂ, a ≤ z.re → z.re ≤ b → |z.im| ≤ T → DifferentiableAt ℂ F z) :
    hor F a b (-T) - hor F a b T + I * vert F b T - I * vert F a T = 0 := by
  let z : ℂ := a+(-T:ℝ)*I
  let w : ℂ := b+T*I
  have hz : z.re = a := by simp [z]
  have hw : w.re = b := by simp [w]
  have hz' : z.im = -T := by simp [z]
  have hw' : w.im = T := by simp [w]
  have he := integral_boundary_rect_eq_zero_of_differentiableOn F z w
  rw [hz,hw,hz',hw',uIcc_of_le hab,uIcc_of_le (neg_le_self ht)] at he
  refine he ?_
  intro x hx
  exact (hd x hx.1.1 hx.1.2 (abs_le.mpr hx.2)).differentiableWithinAt

theorem difference (hab : a ≤ b) (ht : 0 ≤ T)
    (hd : ∀ z : ℂ, a ≤ z.re → z.re ≤ b → |z.im| ≤ T → DifferentiableAt ℂ F z) :
    ‖vert F b T - vert F a T‖ ≤ ‖hor F a b T‖ + ‖hor F a b (-T)‖ := by
  have he : I*(vert F b T - vert F a T) = hor F a b T - hor F a b (-T) := by
    linear_combination boundary hab ht hd
  calc
    _ = ‖I*(vert F b T - vert F a T)‖ := by rw [norm_mul,norm_I,one_mul]
    _ ≤ _ := by rw [he]; exact norm_sub_le _ _

end BPSW.PerronRect

#check @BPSW.PerronRect.boundary
#check @BPSW.PerronRect.difference
#print axioms BPSW.PerronRect.boundary
#print axioms BPSW.PerronRect.difference
