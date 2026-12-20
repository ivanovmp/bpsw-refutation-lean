import BPSW.MarginTail
import BPSW.MarginPoint
import BPSW.FreezeSupport

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical
open Filter BPSW.SlotRows BPSW.SlotIndex BPSW.TerminalMean BPSW.TerminalClip

namespace BPSW.MarginBeta


open BPSW.FreezeBound BPSW.FreezeFixed

variable {N v n R y : ℕ}

theorem large (_hN : 2 ≤ N) (hv : v ∈ Finset.Icc 1 (2*N)) :
    N < (2*N/v)*v := by
  obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hv
  have he := Nat.mod_add_div (2*N) v
  have hr := Nat.mod_lt (2*N) hl
  have hpos : 1 ≤ 2*N/v := (Nat.le_div_iff_mul_le hl).mpr (by simpa using hu)
  have ht := Nat.le_mul_of_pos_right v hpos
  rw [mul_comm (2*N/v)]
  omega

theorem point (hN : 2 ≤ N) (hR : 0 < R) (hv : v ∈ Finset.Icc 1 (2*N))
    (p w n : ℕ) (e : ℝ) :
    |beta N p R w n e v| ≤ major N R w n e v := by
  obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hv
  have hpos : 1 ≤ 2*N/v := (Nat.le_div_iff_mul_le hl).mpr (by simpa using hu)
  exact (price p w n e hN hR hpos hl (large hN hv) (Nat.div_mul_le_self _ _)).1

theorem bounded (hN : 2 ≤ N) (hR : 0 < R) (hv : v ∈ Finset.Icc 1 (2*N))
    (p w n : ℕ) (e : ℝ) :
    |beta N p R w n e v| ≤ n * FreezeSum.C n R e := by
  obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hv
  have hp : 0 < H N := Real.log_pos (by exact_mod_cast (show 1 < 2*N by omega))
  exact (point hN hR hv p w n e).trans (mul_le_mul_of_nonneg_right
    (MarginPoint.bound hp hl (Real.log_le_log (by positivity) (Nat.cast_le.mpr hu)) w n)
    (FreezeSum.positive _ _ _))

theorem initial (hN : 2 ≤ N) (hR : 0 < R) (hn : 6*(n:ℝ) ≤ H N)
    (hy : 1 ≤ y) (hu : y ≤ 2*N) (p w : ℕ) (e : ℝ) :
    ∑ v ∈ Finset.Icc 1 y, |beta N p R w n e v| ≤
      (6 * budget n R e / H N) * y := by
  have hp : 0 < H N := Real.log_pos (by exact_mod_cast (show 1 < 2*N by omega))
  refine (Finset.sum_le_sum (s := Finset.Icc 1 y) (fun v hv =>
    point hN hR (Finset.Icc_subset_Icc le_rfl hu hv) p w n e)).trans ?_
  unfold major
  rw [← Finset.sum_mul]
  have hl : Real.log y ≤ H N := Real.log_le_log (by positivity) (Nat.cast_le.mpr hu)
  exact (mul_le_mul_of_nonneg_right (MarginTail.bound w hy hp hl hn)
    (FreezeSum.positive _ _ _)).trans_eq (by unfold budget; ring)

end BPSW.MarginBeta

#check @BPSW.MarginBeta.large
#check @BPSW.MarginBeta.point
#check @BPSW.MarginBeta.bounded
#check @BPSW.MarginBeta.initial
#print axioms BPSW.MarginBeta.large
#print axioms BPSW.MarginBeta.point
#print axioms BPSW.MarginBeta.bounded
#print axioms BPSW.MarginBeta.initial
