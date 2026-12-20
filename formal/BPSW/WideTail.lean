import BPSW.WideIdent

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.WideTail


open BPSW.WideDiff BPSW.WideDyad BPSW.WideLimit DirichletCharacter
variable {q m : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} {z : ℂ}

omit [NeZero q] in
theorem price (hz : |z.re-1| ≤ 1/4) (hm : ((q:ℝ)*(|z.im|+3))^2 ≤ (2:ℝ)^m) :
    8*(q:ℝ)*(2+‖z‖)*ratio^m ≤ 16 := by
  have he : ratio^2 = (1:ℝ)/2 := by
    rw [ratio,sq,← Real.exp_add,show -(1/2)*Real.log 2 + -(1/2)*Real.log 2 = -Real.log 2 by ring,
      Real.exp_neg,Real.exp_log (by norm_num),one_div]
  have hr := decay.1
  have hu : (q:ℝ)*(|z.im|+3)*ratio^m ≤ 1 := by
    apply (sq_le_sq₀ (by positivity) zero_le_one).mp
    rw [mul_pow,← pow_mul,mul_comm m 2,pow_mul,he,div_pow,one_pow,one_pow,
      mul_one_div,div_le_iff₀ (by positivity),one_mul]
    exact hm
  have hs : 2+‖z‖ ≤ 2*(|z.im|+3) := by
    have h := Complex.norm_le_abs_re_add_abs_im z
    have hl := (abs_le.mp hz).1
    have hh := (abs_le.mp hz).2
    rw [abs_of_nonneg (by linarith : 0 ≤ z.re)] at h
    linarith [abs_nonneg z.im]
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 8*(q:ℝ))) (by positivity : 0 ≤ ratio^m)).trans ?_
  linarith only [hu]

theorem bound {P : ℝ} (hχ : χ.IsPrimitive) (hz : |z.re-1| ≤ 1/4)
    (hn : χ ≠ 1 ∨ z ≠ 1) (hm : ((q:ℝ)*(|z.im|+3))^2 ≤ (2:ℝ)^m)
    (hp : 0 ≤ P) (hP : χ = 1 → Real.exp ((1-z.re)*Real.log 2)^m ≤ ‖z-1‖*P) :
    ‖LFunction χ z‖ ≤ ‖S χ (2^m) z‖ + P + 16 := by
  have hh : 1/2 < z.re := by linarith [(abs_le.mp hz).1]
  have hg : 0 < ‖g χ z‖ := by
    rw [norm_pos_iff,g]
    split
    · next he => exact sub_ne_zero.mpr (hn.resolve_left (not_not.mpr he))
    exact one_ne_zero
  have he := error hχ hh m
  rw [WideIdent.eq hχ hh hn] at he
  have h₁ : ‖g χ z * LFunction χ z - Q χ (2^m) z‖ ≤ ‖g χ z‖ * 16 :=
    he.trans (by
      have h := mul_le_mul_of_nonneg_left (price hz hm) hg.le
      convert h using 1
      ring)
  have h₂ : ‖Q χ (2^m) z‖ ≤ ‖g χ z‖*(‖S χ (2^m) z‖+P) := by
    rw [Q,mul_add]
    refine (norm_add_le _ _).trans (add_le_add (norm_mul _ _).le ?_)
    split
    · next hc => rw [WideIdent.power,g,if_pos hc]; exact hP hc
    rw [norm_zero]
    exact mul_nonneg hg.le hp
  have hi := norm_add_le (g χ z * LFunction χ z - Q χ (2^m) z) (Q χ (2^m) z)
  rw [sub_add_cancel,norm_mul] at hi
  apply le_of_mul_le_mul_left _ hg
  rw [mul_add]
  exact hi.trans ((add_le_add h₁ h₂).trans_eq (add_comm _ _))

end BPSW.WideTail

#check @BPSW.WideTail.price
#check @BPSW.WideTail.bound
#print axioms BPSW.WideTail.price
#print axioms BPSW.WideTail.bound
