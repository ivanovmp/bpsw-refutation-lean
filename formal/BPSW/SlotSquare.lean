import BPSW.SlotLevel
import BPSW.SlotProduct

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical
open Filter BPSW.SlotRows BPSW.SlotIndex BPSW.SlotAxis BPSW.MassConvolution

namespace BPSW.SlotSquare


open BPSW.SlotLevel BPSW.SlotProduct BPSW.SlotValue BPSW.SlotTelescoping

variable {m i j R n : ℕ} {c : ℝ} (p w : ℕ) (e : ℝ)

theorem item (hm : 1 < m) (hj : 1 ≤ j) (hn : j ≤ n) (hR : 0 < R) (hc : 0 ≤ c) :
    |E (P w) (fun d => U w d c) e (tests p R m) m j| ≤
      (j.factorial:ℝ) * (fee w m c * cap R n e / Real.log m) := by
  have hb : 0 ≤ cap R n e := by unfold cap; positivity
  have hl := Real.log_pos (show (1:ℝ) < m by exact_mod_cast hm)
  have he : |SlotJoin.squares (P w) (fun d => U w d c) m j
      (level e (tests p R m) j)| ≤ j * (Real.log m ^ j * fee w m c * cap R n e) := by
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    have ht := Finset.sum_le_sum (s := Finset.range j) (fun i hi =>
      SlotProduct.bound w hm hj (Finset.mem_range.mp hi) hc hb (level e (tests p R m) j)
        (fun l h => SlotLevel.bound e hR hn ((mem (by omega : 0 < m)).mp h).1))
    simpa only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] using ht
  have hg : 0 ≤ SlotTelescoping.norm m j / Real.log m := by unfold SlotTelescoping.norm; positivity
  rw [E,abs_mul,abs_of_nonneg hg]
  refine (mul_le_mul_of_nonneg_right he hg).trans_eq ?_
  have hf : j.factorial = j*(j-1).factorial := by
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hj)
    exact Nat.factorial_succ i
  rw [hf,Nat.cast_mul,SlotTelescoping.norm]
  field_simp

noncomputable def cost (R n : ℕ) (e : ℝ) :=
  (∑ j ∈ Finset.Ico 1 n, (j.factorial:ℝ)) * cap R n e

theorem pointwise (hm : 1 < m) (n : ℕ) (hR : 0 < R) (hc : 0 ≤ c) :
    |SlotSum.square p R w n e c m| ≤ cost R n e * fee w m c / Real.log m := by
  rw [SlotSum.square]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  refine (Finset.sum_le_sum fun j hj => item p w e hm (Finset.mem_Ico.mp hj).1
    (Finset.mem_Ico.mp hj).2.le hR hc).trans_eq ?_
  rw [← Finset.sum_mul,cost]; ring

end BPSW.SlotSquare

#check @BPSW.SlotSquare.item
#check @BPSW.SlotSquare.pointwise
#print axioms BPSW.SlotSquare.item
#print axioms BPSW.SlotSquare.pointwise
