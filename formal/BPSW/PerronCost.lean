import BPSW.PerronRight
import BPSW.PerronSharp

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.PerronCost


open BPSW.PerronRight BPSW.PerronDistance BPSW.PerronRect BPSW.PerronKernel
variable {c T : ℝ} {y n : ℕ}

theorem sharp (hc : 1 ≤ c) (ht : 2*c ≤ T) (hn : 0 < n) :
    ‖cost c T y n‖ ≤ 13*(Real.exp (c*lag y n)/(T*|lag y n|)) := by
  have he : lag y n = Real.log (point y/(n:ℝ)) := by
    rw [Real.log_div (by unfold point; positivity) (by positivity)]
    rfl
  have hi : 0 < lag y n ↔ n ≤ y := by rw [he,log_pos_iff hn]
  unfold cost
  simp only [← hi]
  exact PerronSharp.bound (by linarith) ht (he.symm ▸ log_ne_zero hn)

theorem away (hc : 1 ≤ c) (ht : 2*c ≤ T) (hn : 0 < n)
    (hfar : (n:ℝ) < point y/2 ∨ 2*point y < n) (w : ℕ → ℂ) :
    ‖w n * cost c T y n‖ ≤ (26*Real.exp (c*Real.log (point y))/T) * mass w c n := by
  have hp : 0 < T := by linarith
  have hy : 0 < point y := by unfold point; positivity
  have hl := far hy (Nat.cast_pos.mpr hn) hfar
  rw [Real.log_div hy.ne' (by positivity)] at hl
  rw [norm_mul]
  have hw := (sharp (y := y) hc ht hn).trans
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (Real.exp_pos _).le
      (by positivity : 0 < T*(1/2)) (mul_le_mul_of_nonneg_left hl hp.le)) (by norm_num))
  refine (mul_le_mul_of_nonneg_left hw (norm_nonneg _)).trans_eq ?_
  unfold lag mass
  rw [mul_sub,sub_eq_add_neg,Real.exp_add,neg_mul]
  ring

theorem close (hc : 1 ≤ c) (hc' : c ≤ 2) (ht : 2*c ≤ T) (hn : 0 < n)
    (hl : point y/2 ≤ n) (hu : (n:ℝ) ≤ 2*point y) :
    ‖cost c T y n‖ ≤ (104*point y/T) * (1/|point y-n|) ∧ ‖cost c T y n‖ ≤ 12*T := by
  have hp : 0 < T := by linarith
  have hy : 0 < point y := by unfold point; positivity
  have hn' := (Nat.cast_pos.mpr hn : (0:ℝ) < n)
  have he : lag y n = Real.log (point y/(n:ℝ)) := (Real.log_div hy.ne' hn'.ne').symm
  have hf : Real.exp (c*lag y n) ≤ 4 := by
    have hh := Real.log_le_log (div_pos hy hn') ((div_le_iff₀ hn').mpr
      (show point y ≤ 2*(n:ℝ) by linarith))
    rw [he]
    calc
      _ ≤ Real.exp (2*Real.log 2) := Real.exp_le_exp.mpr
        ((mul_le_mul_of_nonneg_left hh (by linarith : 0 ≤ c)).trans
          (mul_le_mul_of_nonneg_right hc' (Real.log_nonneg (by norm_num))))
      _ = 4 := by rw [two_mul,Real.exp_add,Real.exp_log (by norm_num)]; norm_num
  have hd : 0 < |point y-(n:ℝ)| := by
    apply abs_pos.mpr
    intro hz
    have h := log_ne_zero (y := y) hn
    rw [sub_eq_zero.mp hz,div_self hn'.ne',Real.log_one] at h
    contradiction
  constructor
  · have hh := near hy hn' hu
    rw [← he] at hh
    refine (sharp hc ht hn).trans ?_
    have hpos : 0 < T*(|point y-n|/(2*point y)) := by positivity
    refine (mul_le_mul_of_nonneg_left (div_le_div₀ (by norm_num) hf hpos
      (mul_le_mul_of_nonneg_left hh hp.le)) (by norm_num : (0:ℝ) ≤ 13)).trans_eq ?_
    field_simp
    ring
  · refine (norm_sub_le _ _).trans ?_
    have hh := vertical (by linarith : 0 < c) hp.le (lag y n)
    have hv := (div_le_self (Real.exp_pos (c*lag y n)).le hc).trans hf
    have hi : ‖(if n ≤ y then (2:ℂ)*↑Real.pi else 0)‖ ≤ 8 := by
      split
      · rw [norm_mul,Complex.norm_ofNat,Complex.norm_real,Real.norm_of_nonneg Real.pi_pos.le]
        linarith only [Real.pi_le_four]
      · norm_num
    linarith only [hi,hh,mul_le_mul_of_nonneg_right hv (by positivity : 0 ≤ 2*T),hc,ht]

end BPSW.PerronCost

#check @BPSW.PerronCost.sharp
#check @BPSW.PerronCost.away
#check @BPSW.PerronCost.close
#print axioms BPSW.PerronCost.sharp
#print axioms BPSW.PerronCost.away
#print axioms BPSW.PerronCost.close
