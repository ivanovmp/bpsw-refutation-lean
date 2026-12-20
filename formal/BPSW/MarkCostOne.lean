import BPSW.MarkSquare
import BPSW.MarkMissing

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical
open Filter BPSW.MasterCrt BPSW.ShortCount

namespace BPSW.MarkCostOne


open BPSW.SlotPrice BPSW.MassConvolution BPSW.ShiftTriangle BPSW.MarkAvoid

variable {u v w B z p : ℕ} {h : ℝ}

theorem delta (hw : 1 < w) (hu : 1 ≤ u) (hh : Real.log u ≤ h) :
    |ShiftTriangle.delta w (C w) u| ≤ h + C w := by
  have hc : 0 ≤ C w := div_nonneg zero_le_one (SlotEuler.upper hw).1.le
  have hp := (Real.log_nonneg (by exact_mod_cast hu : (1:ℝ) ≤ u)).trans hh
  rw [ShiftTriangle.delta,Pi.sub_apply]
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · rw [abs_of_nonneg (SlotDivisors.nonneg _ _),P]
    split <;> assumption
  · rw [U]
    split
    · exact (abs_of_nonneg hc).le
    · rw [abs_zero]; exact hc

theorem square (hw : 1 < w) (hz : z ≤ B) (hh : Real.log B ≤ h)
    (hp : p.Prime) (hv : ¬p ∣ v) (hb : p^2 ≤ B) :
    (∑ u ∈ Finset.Ioc z B, if u*v ≡ 1 [MOD p^2] then |ShiftTriangle.delta w (C w) u| else 0) ≤
      (h+C w) * (2*(B:ℝ)/(p:ℝ)^2) := by
  have hc : 0 ≤ C w := div_nonneg zero_le_one (SlotEuler.upper hw).1.le
  have hB : 1 ≤ B := le_trans (Nat.one_le_pow _ _ hp.pos) hb
  have hh' := (Real.log_nonneg (by exact_mod_cast hB : (1:ℝ) ≤ B)).trans hh
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (MarkSquare.bound hp hv hz hb)
    (add_nonneg hh' hc))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun u hu => ?_
  have h' : 1 ≤ u := (Nat.zero_le _).trans_lt (Finset.mem_Ioc.mp hu).1
  split
  · rw [mul_one]
    exact delta hw h' ((Real.log_le_log (by positivity)
      (Nat.cast_le.mpr (Finset.mem_Ioc.mp hu).2)).trans hh)
  · rw [mul_zero]

end BPSW.MarkCostOne

#check @BPSW.MarkCostOne.delta
#check @BPSW.MarkCostOne.square
#print axioms BPSW.MarkCostOne.delta
#print axioms BPSW.MarkCostOne.square
