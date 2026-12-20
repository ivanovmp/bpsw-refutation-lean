import BPSW.TerminalProductLip
import BPSW.TerminalMean

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical
open Filter BPSW.SlotRows BPSW.SlotIndex BPSW.TerminalMean

namespace BPSW.TerminalAverage


open BPSW.SlotJoin BPSW.TerminalPrefix BPSW.SlotReplace
variable {m t j i : ℕ} {l a : List ℕ} {B : ℝ} {f g : Test}

theorem merged (hm : 1 < m) (hl : l ∈ rows m (j+1)) (hi : i < j) :
    merge i l ∈ rows m j := by
  have hp : 0 < m := by omega
  obtain ⟨he,hq⟩ := (mem hp).mp hl
  obtain ⟨h1,h2,_,_⟩ := contract (by omega : i+1 < l.length) (positive hp hl)
  exact (mem hp).mpr ⟨Nat.succ.inj (h1.trans he),h2.trans hq⟩

theorem average (hm : 1 < m) (ht : 1 < t) (hB : 0 ≤ B)
    (hl : l ∈ rows m (j+2)) (ha : a ∈ rows t (j+2))
    (h : ∀ l ∈ rows m (j+1), ∀ a ∈ rows t (j+1),
      |f l - g a| ≤ B * D m t (j+1) l a / j) :
    |avg (j+1) f l - avg (j+1) g a| ≤ B * D m t (j+2) l a / ↑(j+1:ℕ) := by
  rw [avg,avg,← sub_div,abs_div,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (j+1)),← Finset.sum_sub_distrib]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum (fun i hi => h _ (merged hm hl (Finset.mem_range.mp hi))
    _ (merged ht ha (Finset.mem_range.mp hi)))).trans ?_
  rw [← Finset.sum_div,← Finset.mul_sum,sum_merge (by omega : 1 ≤ j+1) hm ht hl ha,
    Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
  by_cases hj : j = 0
  · rw [hj,Nat.cast_zero,div_zero]
    exact mul_nonneg hB (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  rw [mul_left_comm,mul_div_cancel_left₀ _ (by positivity)]

end BPSW.TerminalAverage

#check @BPSW.TerminalAverage.merged
#check @BPSW.TerminalAverage.average
#print axioms BPSW.TerminalAverage.merged
#print axioms BPSW.TerminalAverage.average
