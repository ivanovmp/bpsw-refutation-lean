import BPSW.FreezeHarmonic
import BPSW.SlotProduct

set_option Elab.async false
set_option maxHeartbeats 650000

open scoped BigOperators Classical
open BPSW.SlotRows BPSW.SlotIndex BPSW.SlotAxis BPSW.MassConvolution

namespace BPSW.MarginPoint

private theorem rows_bound (w : ℕ) {v j : ℕ} (hv : 0 < v) (hj : 1 ≤ j) :
    (∑ l ∈ rows v j, (l.map (P w)).prod) ≤ (Real.log v)^j := by
  have h0 : 0 < j := hj
  have hlog : 0 ≤ Real.log v := Real.log_nonneg (by exact_mod_cast hv)
  calc
    _ ≤ ∑ l ∈ rows v j, others (P w) 0 l * Real.log v := by
      refine Finset.sum_le_sum fun l hl => ?_
      have hd := SlotDivisors.member hv hl h0
      have hentry : P w (entry 0 l) ≤ Real.log v := by
        unfold P
        split
        · exact Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_mem_divisors hd))
            (Nat.cast_le.mpr (Nat.le_of_dvd hv (Nat.mem_divisors.mp hd).1))
        · exact hlog
      have hi := h0.trans_eq ((SlotRows.mem hv).mp hl).1.symm
      rw [← SlotAxis.restore (P w) hi]
      exact mul_le_mul_of_nonneg_left hentry (SlotDivisors.pos w 0 l)
    _ = (∑ l ∈ rows v j, others (P w) 0 l) * Real.log v := (Finset.sum_mul ..).symm
    _ ≤ (Real.log v)^(j-1)*Real.log v :=
      mul_le_mul_of_nonneg_right (SlotProduct.sum_other w hv hj h0) hlog
    _ = _ := by rw [← pow_succ, Nat.sub_add_cancel hj]

theorem bound {h : ℝ} {v : ℕ} (hh : 0 < h) (hv : 0 < v) (hlog : Real.log v ≤ h)
    (w n : ℕ) : FreezeHarmonic.weight h w n v ≤ (n:ℝ) := by
  have hvlog : 0 ≤ Real.log v := Real.log_nonneg (by exact_mod_cast hv)
  unfold FreezeHarmonic.weight
  calc
    _ ≤ ∑ _j ∈ Finset.Ico 1 n, (1:ℝ) := by
      refine Finset.sum_le_sum fun j hj => (div_le_one (pow_pos hh j)).mpr ?_
      exact (rows_bound w hv (Finset.mem_Ico.mp hj).1).trans (pow_le_pow_left₀ hvlog hlog j)
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Ico, mul_one]
      exact Nat.cast_le.mpr (Nat.sub_le n 1)

theorem one (h : ℝ) (w n : ℕ) : FreezeHarmonic.weight h w n 1 = 0 := by
  unfold FreezeHarmonic.weight
  refine Finset.sum_eq_zero fun j hj => ?_
  have hj' := (Finset.mem_Ico.mp hj).1
  have hsum : (∑ l ∈ rows 1 j, (l.map (P w)).prod) ≤ 0 := by
    simpa only [Nat.cast_one, Real.log_one, zero_pow (Nat.ne_of_gt hj')] using
      rows_bound w (by decide : 0 < (1:ℕ)) hj'
  have h0 : 0 ≤ ∑ l ∈ rows 1 j, (l.map (P w)).prod := by
    refine Finset.sum_nonneg fun l _ => List.prod_nonneg fun x hx => ?_
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp hx
    exact SlotDivisors.nonneg w q
  rw [le_antisymm hsum h0, zero_div]

end BPSW.MarginPoint

#check @BPSW.MarginPoint.bound
#check @BPSW.MarginPoint.one
#print axioms BPSW.MarginPoint.bound
#print axioms BPSW.MarginPoint.one
