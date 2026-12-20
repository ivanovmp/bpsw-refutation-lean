import BPSW.TerminalLists

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical
open Filter BPSW.SlotRows BPSW.SlotReplace BPSW.MassConvolution

namespace BPSW.TerminalTail


variable {x y : ℕ}

noncomputable def clipped (w y : ℕ) (l : List ℕ) :=
  if l.tail.prod ≤ y then (l.map (P w)).prod else 0

theorem prod_pos (w : ℕ) (l : List ℕ) : 0 ≤ (l.map (P w)).prod := by
  induction l with
  | nil => simp
  | cons a l ih => exact mul_nonneg (SlotDivisors.nonneg _ _) ih

theorem restricted (w j : ℕ) (hy : 1 ≤ y) (hx : y ≤ x) :
    (j.factorial:ℝ) * (∑ m ∈ Finset.Icc 1 x, ∑ l ∈ rows m (j+1), clipped w y l) ≤
      6 * x * (Real.log y + 6*j)^j := by
  have hh (t : ℕ) (ht : t ∈ Finset.Icc 1 x) :
      (∑ q ∈ Finset.Icc 1 (x/t), ∑ l ∈ rows t j, clipped w y (q::l)) ≤
        if t ≤ y then 6 * x * (∑ l ∈ rows t j, (l.map (P w)).prod / (t:ℝ)) else 0 := by
    have hl := (Finset.mem_Icc.mp ht).1
    rw [Finset.sum_comm]
    split
    · next hu =>
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun l hh => ?_
      have he := ((mem hl).mp hh).2
      simp only [clipped,List.tail_cons,he,if_pos hu,List.map_cons,List.prod_cons,
        ← Finset.sum_mul]
      have ht' : (↑(x/t:ℕ):ℝ) ≤ x / (t:ℝ) := Nat.cast_div_le
      exact (mul_le_mul_of_nonneg_right ((TerminalHarmonic.raw w _).trans
        (mul_le_mul_of_nonneg_left ht' (by norm_num))) (prod_pos _ _)).trans_eq (by ring)
    · next hu =>
      exact le_of_eq (Finset.sum_eq_zero fun l hh => Finset.sum_eq_zero fun q _ => by
        simp only [clipped,List.tail_cons,((mem hl).mp hh).2,if_neg hu])
  rw [TerminalRows.cons,TerminalRows.flip]
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hh) (Nat.cast_nonneg _)).trans ?_
  have he : (Finset.Icc 1 x).filter (fun t => t ≤ y) = Finset.Icc 1 y := by
    ext t; simp only [Finset.mem_filter,Finset.mem_Icc]; omega
  rw [← Finset.sum_filter,he,← Finset.mul_sum,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (TerminalLists.weighted w hy j) (by positivity)

end BPSW.TerminalTail

#check @BPSW.TerminalTail.prod_pos
#check @BPSW.TerminalTail.restricted
#print axioms BPSW.TerminalTail.prod_pos
#print axioms BPSW.TerminalTail.restricted
