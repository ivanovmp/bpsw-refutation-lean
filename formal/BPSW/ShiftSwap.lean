import BPSW.SlotReplace
import BPSW.TerminalSwap
import Mathlib.Data.List.Perm.Basic

set_option Elab.async false
set_option maxHeartbeats 650000

open scoped BigOperators Classical
open BPSW.SlotRows BPSW.SlotAxis BPSW.SlotIndex

namespace BPSW.ShiftSwap

private theorem others_eraseIdx (P : ℕ → ℝ) (i : ℕ) (l : List ℕ) :
    others P i l = ((l.eraseIdx i).map P).prod := by
  induction i generalizing l with
  | zero => cases l <;> rfl
  | succ i ih =>
    cases l with
    | nil => rfl
    | cons q l =>
      simp only [others, List.eraseIdx_cons_succ, List.map_cons, List.prod_cons, ih]

private theorem entry_cons_erase_perm {i : ℕ} {l : List ℕ} (hi : i < l.length) :
    (entry i l :: l.eraseIdx i).Perm l := by
  rw [entry, List.getElem?_eq_getElem hi, Option.getD_some]
  exact List.getElem_cons_eraseIdx_perm hi

theorem others_swap (P : ℕ → ℝ) {i : ℕ} {l : List ℕ} (hi : i < l.length) :
    others P i (TerminalSwap.swap 0 i l) = others P 0 l := by
  have h0 : 0 < l.length := (Nat.zero_le i).trans_lt hi
  have hp := TerminalSwap.perm h0 hi
  have hi' : i < (TerminalSwap.swap 0 i l).length := hi.trans_eq hp.length_eq.symm
  have he := TerminalSwap.entry h0 hi hi
  rw [Equiv.swap_apply_right] at he
  have hmove := (entry_cons_erase_perm hi').trans hp
  rw [he] at hmove
  have htail := (hmove.trans (entry_cons_erase_perm h0).symm).cons_inv
  simp only [others_eraseIdx]
  exact (htail.map P).prod_eq

theorem marked_eq {N j i : ℕ} (hN : 0 < N) (hi : i < j)
    (P D : SlotReplace.Weight) (F : SlotReplace.Test) :
    SlotReplace.marked P D N j i F =
      ∑ l ∈ rows N j, others P 0 l * D (entry 0 l) * F (TerminalSwap.swap 0 i l) := by
  let W (l : List ℕ) := others P i l * D (entry i l) * F l
  have h0 : 0 < j := (Nat.zero_le i).trans_lt hi
  have hsum := TerminalSwap.sum_eq hN h0 hi (fun _ => 1) W
  have hone (l : List ℕ) : (l.map (fun _ => (1:ℝ))).prod = 1 := by
    refine List.prod_eq_one fun v hv => ?_
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hv
    rfl
  simp only [hone, one_mul] at hsum
  calc
    _ = ∑ l ∈ rows N j, W (TerminalSwap.swap 0 i l) := hsum.symm
    _ = _ := by
      refine Finset.sum_congr rfl fun l hl => ?_
      have hil := hi.trans_eq ((SlotRows.mem hN).mp hl).1.symm
      have h0l := (Nat.zero_le i).trans_lt hil
      dsimp only [W]
      rw [others_swap P hil, TerminalSwap.entry h0l hil hil, Equiv.swap_apply_right]

end BPSW.ShiftSwap

#check @BPSW.ShiftSwap.others_swap
#check @BPSW.ShiftSwap.marked_eq
#print axioms BPSW.ShiftSwap.others_swap
#print axioms BPSW.ShiftSwap.marked_eq
