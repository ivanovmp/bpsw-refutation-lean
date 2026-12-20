import BPSW.ShiftSwap
import BPSW.TerminalRows

set_option Elab.async false
set_option maxHeartbeats 650000

open scoped BigOperators Classical
open BPSW.SlotRows BPSW.SlotAxis BPSW.SlotIndex BPSW.SlotReplace

namespace BPSW.ShiftRows

theorem sum (N j : ℕ) {i : ℕ} (hi : i < j+1) (P D A : Weight) (H : ℕ → Test) :
    (∑ m ∈ Finset.Ioc N (2*N), A m * marked P D m (j+1) i (H m)) =
      ∑ u ∈ Finset.Icc 1 (2*N), ∑ v ∈ Finset.Icc 1 (2*N/u),
        if N < u*v then A (u*v) * D u *
          (∑ l ∈ rows v j, (l.map P).prod * H (u*v) (TerminalSwap.swap 0 i (u::l)))
        else 0 := by
  let F (l : List ℕ) :=
    if N < l.prod then A l.prod * (others P 0 l * D (entry 0 l) *
      H l.prod (TerminalSwap.swap 0 i l)) else 0
  have hI : Finset.Ioc N (2*N) = (Finset.Icc 1 (2*N)).filter (fun m => N < m) := by
    ext m
    simp only [Finset.mem_Ioc, Finset.mem_filter, Finset.mem_Icc]
    omega
  calc
    _ = ∑ m ∈ Finset.Icc 1 (2*N), ∑ l ∈ rows m (j+1), F l := by
      rw [hI, Finset.sum_filter]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hm0 : 0 < m := (Finset.mem_Icc.mp hm).1
      by_cases h : N < m
      · rw [if_pos h, ShiftSwap.marked_eq hm0 hi, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l hl => ?_
        have hp := ((SlotRows.mem hm0).mp hl).2
        simp only [F, hp, if_pos h]
      · rw [if_neg h]
        symm
        refine Finset.sum_eq_zero fun l hl => ?_
        have hp := ((SlotRows.mem hm0).mp hl).2
        simp only [F, hp, if_neg h]
    _ = ∑ u ∈ Finset.Icc 1 (2*N), ∑ v ∈ Finset.Icc 1 (2*N/u),
        ∑ l ∈ rows v j, F (u::l) := TerminalRows.cons (2*N) j F
    _ = _ := by
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v hv => ?_
      have hv0 : 0 < v := (Finset.mem_Icc.mp hv).1
      by_cases h : N < u*v
      · rw [if_pos h, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l hl => ?_
        have hp := ((SlotRows.mem hv0).mp hl).2
        simp only [F, List.prod_cons, hp, others, entry, List.getElem?_cons_zero,
          Option.getD_some, if_pos h]
        ring
      · rw [if_neg h]
        refine Finset.sum_eq_zero fun l hl => ?_
        have hp := ((SlotRows.mem hv0).mp hl).2
        simp only [F, List.prod_cons, hp, if_neg h]

end BPSW.ShiftRows

#check @BPSW.ShiftRows.sum
#print axioms BPSW.ShiftRows.sum
