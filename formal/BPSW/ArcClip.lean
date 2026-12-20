import BPSW.ArcLipschitz
import BPSW.ArcSmooth

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.ArcClip


open BPSW.ArcNode BPSW.ArcLipschitz BPSW.ArcSmooth

def inside (x : ℝ) := -1 ≤ x ∧ x ≤ 4

noncomputable def arg (X x y : ℝ) := X * (Real.exp x - Real.exp y)
noncomputable def clip (X lam a b : ℝ) :=
  if inside a ∧ inside b then K lam (arg X a b) else 0
noncomputable def edge (d : ℝ) : ℝ := if d = 0 then 1 else 0
noncomputable def band (w : ℝ) : ℝ := if |w| ≤ 1 then 1 else 0

variable {X x y a b w d : ℝ}

theorem move (hx : x ≤ 3) (hy : y ≤ 3) (ha : inside a) (hb : inside b) (hX : 0 ≤ X) :
    |arg X x y - arg X a b| ≤ 64*X * (|x-a| + |y-b|) := by
  have he : arg X x y - arg X a b =
      X * ((Real.exp x - Real.exp a) - (Real.exp y - Real.exp b)) := by unfold arg; ring
  rw [he,abs_mul,abs_of_nonneg hX]
  exact (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add
    (exp_upper (by linarith : x ≤ 4) ha.2) (exp_upper (by linarith : y ≤ 4) hb.2))) hX).trans_eq
      (by ring)

noncomputable def gap (w : ℝ) := abs (|w| - 1)
noncomputable def rate (w lam : ℝ) := 1 / gap w + 8 * |lam| * band w

theorem rate_nonneg (w lam : ℝ) : 0 ≤ rate w lam := by
  unfold rate gap band
  split <;> positivity

private theorem jump (lam : ℝ) (hd : gap w ≤ d) :
    1 ≤ edge (gap w) + rate w lam * d := by
  have hn : 0 ≤ gap w := abs_nonneg _
  by_cases hz : gap w = 0
  · rw [edge,if_pos hz]
    exact le_add_of_nonneg_right (mul_nonneg (rate_nonneg _ _) (hn.trans hd))
  have hp := lt_of_le_of_ne hn (Ne.symm hz)
  have he : 1 / gap w ≤ rate w lam := by
    unfold rate band
    exact le_add_of_nonneg_right (by split <;> positivity)
  rw [edge,if_neg hz,zero_add]
  exact le_trans (le_of_eq (div_mul_cancel₀ (1:ℝ) hz).symm)
    (mul_le_mul he hd hn (rate_nonneg _ _))

theorem point (hx : 0 ≤ x ∧ x ≤ 3) (hy : 0 ≤ y ∧ y ≤ 3) (hX : 1 ≤ X) (lam : ℝ)
    (hw : w = arg X x y) :
    ‖K lam w - clip X lam a b‖ ≤ edge (gap w) +
      (rate w lam * (64 * X)) * (|x-a| + |y-b|) := by
  rw [mul_assoc (rate w lam)]
  have he : 0 ≤ edge (gap w) := by unfold edge; split <;> norm_num
  have hn := add_nonneg he (mul_nonneg (rate_nonneg w lam)
    (show 0 ≤ 64*X*(|x-a| + |y-b|) by
      have : 0 ≤ X := by linarith
      positivity))
  by_cases hi : inside a ∧ inside b
  · rw [clip,if_pos hi]
    have hm := move hx.2 hy.2 hi.1 hi.2 (by linarith : 0 ≤ X)
    rw [← hw] at hm
    have hh := (abs_abs_sub_abs_le_abs_sub w (arg X a b)).trans hm
    rw [abs_le] at hh
    by_cases hw' : |w| ≤ 1 <;> by_cases hu : |arg X a b| ≤ 1
    · rw [K,K,if_pos hw',if_pos hu]
      refine (ArcLipschitz.phase _ _).trans ?_
      rw [← mul_sub,abs_mul,← mul_assoc]
      have h' : 8 * |lam| ≤ rate w lam := by
        rw [rate,band,if_pos hw',mul_one]
        exact le_add_of_nonneg_left (by unfold gap; positivity)
      exact le_add_of_nonneg_of_le he
        (mul_le_mul h' hm (abs_nonneg _) (rate_nonneg _ _))
    · rw [K,K,if_pos hw',if_neg hu,sub_zero,norm_e]
      exact jump lam (by unfold gap; rw [abs_le]; constructor <;> linarith)
    · rw [K,K,if_neg hw',if_pos hu,zero_sub,norm_neg,norm_e]
      exact jump lam (by unfold gap; rw [abs_le]; constructor <;> linarith)
    · rw [K,K,if_neg hw',if_neg hu,sub_zero,norm_zero]
      exact hn
  rw [clip,if_neg hi,sub_zero,K]
  split
  · rename_i h
    rw [norm_e]
    have h1 : 1 ≤ |x-a| + |y-b| := by
      unfold inside at hi
      by_contra! h'
      have h2 := abs_lt.mp (show |x-a| < 1 by linarith [abs_nonneg (y-b)])
      have h3 := abs_lt.mp (show |y-b| < 1 by linarith [abs_nonneg (x-a)])
      exact hi ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩
    refine jump lam (le_trans ?_ (one_le_mul_of_one_le_of_one_le (by linarith : 1 ≤ 64*X) h1))
    unfold gap
    rw [abs_le]
    constructor <;> linarith [abs_nonneg w]
  · rw [norm_zero]
    exact hn

end BPSW.ArcClip

#check @BPSW.ArcClip.move
#check @BPSW.ArcClip.point
#print axioms BPSW.ArcClip.move
#print axioms BPSW.ArcClip.point
