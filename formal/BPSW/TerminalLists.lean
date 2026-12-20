import BPSW.TerminalRows
import BPSW.TerminalHarmonic
import BPSW.SlotDivisors

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical
open Filter BPSW.SlotRows BPSW.SlotReplace BPSW.MassConvolution

namespace BPSW.TerminalLists


open BPSW.TerminalProduct

theorem rows_zero (m : ℕ) (hm : 1 ≤ m) :
    rows m 0 = if m = 1 then {[]} else ∅ := by
  ext l
  rw [mem hm]
  cases l <;> split <;> simp_all [eq_comm]

theorem total (f : Weight) {x : ℕ} (hx : 1 ≤ x) (j : ℕ) :
    (∑ t ∈ Finset.Icc 1 x, ∑ l ∈ rows t j, (l.map f).prod) = H f j x := by
  induction j generalizing x with
  | zero =>
    rw [H,Finset.sum_eq_single_of_mem 1 (Finset.mem_Icc.mpr ⟨le_rfl,hx⟩)]
    · simp [rows_zero 1 le_rfl]
    intro t ht hn
    simp [rows_zero t (Finset.mem_Icc.mp ht).1,hn]
  | succ j ih =>
    rw [TerminalRows.cons,H]
    refine Finset.sum_congr rfl fun q hq => ?_
    obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hq
    have hh := (Nat.le_div_iff_mul_le hl).mpr (show 1*q ≤ x by simpa using hu)
    rw [← ih hh]
    simp only [List.map_cons,List.prod_cons,Finset.mul_sum]

private theorem divide (l : List ℕ) (f : Weight) :
    (l.map (fun q => f q/q)).prod = (l.map f).prod / l.prod := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons,List.prod_cons,ih,div_mul_div_comm,Nat.cast_mul]

theorem weighted (w : ℕ) {x : ℕ} (hx : 1 ≤ x) (j : ℕ) :
    (j.factorial:ℝ) * (∑ t ∈ Finset.Icc 1 x, ∑ l ∈ rows t j, (l.map (P w)).prod / (t:ℝ)) ≤
      (Real.log x + 6*j)^j := by
  let f : Weight := fun q => P w q / q
  refine le_trans (le_of_eq ?_) (TerminalProduct.upper (f := f)
    (fun q => div_nonneg (SlotDivisors.nonneg _ _) (Nat.cast_nonneg _))
    (fun _ h => TerminalHarmonic.upper w h) hx j)
  rw [← total f hx]
  congr 1
  refine Finset.sum_congr rfl fun t ht => Finset.sum_congr rfl fun l hl => ?_
  unfold f
  rw [divide,((mem (Finset.mem_Icc.mp ht).1).mp hl).2]

end BPSW.TerminalLists

#check @BPSW.TerminalLists.rows_zero
#check @BPSW.TerminalLists.total
#check @BPSW.TerminalLists.weighted
#print axioms BPSW.TerminalLists.rows_zero
#print axioms BPSW.TerminalLists.total
#print axioms BPSW.TerminalLists.weighted
