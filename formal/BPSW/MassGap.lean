import BPSW.MassSlots
import BPSW.MassBand
import BPSW.MassCriterion

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical
open BPSW.MassClass BPSW.MassRough BPSW.MassBox BPSW.ShortTail
open BPSW.BoxDyadic (D left)

namespace BPSW.MassGap


variable {s n m z r j t : ℕ}

theorem loss (ht : 1 < t) (hz : z = t * 2^j) (he : fee r ≤ 1/2) :
    Real.log t * (V t/(1-fee r) - (1-fee r)*V z) ≤
      3 * fee r + (j:ℝ)*(3528 / Real.log t) := by
  have hp : 0 ≤ V t := Finset.prod_nonneg fun p h =>
    sub_nonneg.mpr (le_trans (PrimeMask.limits h).2.1 (by norm_num))
  have hl := Real.log_pos (show (1:ℝ) < t by exact_mod_cast ht)
  have hc : Real.log t * V t ≤ 1 := by
    refine le_trans (mul_le_mul_of_nonneg_right
      (Real.log_le_log (by positivity) (show (t:ℝ) ≤ t+1 by linarith)) hp)
      (PrimeMask.full ht.le (PrimeMask.prime 1 t) ?_)
    exact fun p h h' => PrimeMask.mem.mpr ⟨h,h',h.not_dvd_one⟩
  have hu : V t/(1-fee r) ≤ (1+2*fee r)*V t := by
    rw [div_le_iff₀ (by linarith)]
    have hh : 1 ≤ (1+2*fee r)*(1-fee r) := by
      nlinarith only [mul_nonneg (show 0 ≤ fee r by unfold fee; positivity)
        (sub_nonneg.mpr he)]
    linarith only [mul_le_mul_of_nonneg_right hh hp]
  let b := (j:ℝ)*(3528 / Real.log t)
  have hb : 0 ≤ b := by unfold b; positivity
  have hf : 0 ≤ fee r := by unfold fee; positivity
  have hd : V t - V z ≤ V t*b := by rw [hz]; exact MassBand.upper t j ht
  have hh : V t/(1-fee r) - (1-fee r)*V z ≤ V t*(3*fee r + b) := by
    linarith only [hu,mul_le_mul_of_nonneg_left hd
      (show 0 ≤ 1-fee r by linarith),mul_nonneg hf (mul_nonneg hp hb)]
  refine le_trans (mul_le_mul_of_nonneg_left hh hl.le) ?_
  rw [← mul_assoc]
  exact mul_le_of_le_one_left (by positivity) hc

theorem finite {u x c a b e v w p q : ℝ} (hu : 0 ≤ u) (hc : 0 ≤ c)
    (ha : x*c*((1-e)*v) - c*p ≤ a) (hb : b ≤ x*(w/(1-e)) + q)
    (hl : u*x*(w/(1-e)-(1-e)*v) ≤ 1/128) (hd : u*(p+q) ≤ 1/128) :
    -(c/64) ≤ u*(a-c*b) := by
  have h := mul_le_mul_of_nonneg_left (sub_le_sub ha (mul_le_mul_of_nonneg_left hb hc)) hu
  linarith only [h,mul_le_mul_of_nonneg_left hl hc,mul_le_mul_of_nonneg_left hd hc]

theorem gap (ht : 1 < t) (hz : z = t * 2^j) (hz' : 120120 ≤ z)
    (hu : z ≤ 2^left s m) (hr : Even r) (he : fee r ≤ 1/2) (hn : 0 < n)
    (hl : Real.log (↑(2*n:ℕ):ℝ) * (3 * fee r + (j:ℝ)*(3528 / Real.log t)) ≤
      Real.log t / 128)
    (hd : scale n * (23040 * D s m * (z:ℝ)^(2*r+5) + (t:ℝ)^(2*r+5)) ≤ 1/128) :
    MassCriterion.Gap s m n z t := by
  have he' : fee r < 1 := by linarith
  have ha := (MassSlots.bounds hz' hu hr he' n).1
  have hb := (MassClass.plain ht.le hr he' n).2
  have hc : 0 ≤ center s m := by
    unfold center BoxPrime.mass BoxWeight.mass
    exact div_nonneg (Finset.sum_nonneg fun _ _ => by positivity) (by norm_num)
  have hh := Real.log_nonneg (show (1:ℝ) ≤ ↑(2*n:ℕ) by exact_mod_cast (show 1 ≤ 2*n by omega))
  have hs : 0 ≤ scale n := div_nonneg hh (Nat.cast_nonneg _)
  refine finite hs hc (e := fee r) (v := V z) ?_ hb ?_ hd
  · rw [show center s m * (23040 * D s m * (z:ℝ)^(2*r+5)) =
        BoxPrime.mass s m * D s m * (z:ℝ)^(2*r+5) by unfold center; ring]
    exact ha
  · apply le_of_mul_le_mul_left _ (Real.log_pos (show (1:ℝ) < t by exact_mod_cast ht))
    rw [scale,div_mul_cancel₀ _ (by positivity),mul_left_comm]
    exact (mul_le_mul_of_nonneg_left (loss ht hz he) hh).trans (by linarith only [hl])

end BPSW.MassGap

#check @BPSW.MassGap.loss
#check @BPSW.MassGap.finite
#check @BPSW.MassGap.gap
#print axioms BPSW.MassGap.loss
#print axioms BPSW.MassGap.finite
#print axioms BPSW.MassGap.gap
