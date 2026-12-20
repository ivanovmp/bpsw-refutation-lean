import BPSW.TerminalSwap

set_option Elab.async false
set_option maxHeartbeats 650000

open BPSW.SlotRows BPSW.SlotIndex

namespace BPSW.FreezeRows

theorem row {u v j i : ℕ} {l : List ℕ} (hu : 0 < u) (hv : 0 < v)
    (hl : l ∈ rows v j) (hi : i < j+1) :
    TerminalSwap.swap 0 i (u::l) ∈ rows (u*v) (j+1) := by
  obtain ⟨hlen, hp⟩ := (SlotRows.mem hv).mp hl
  have hi' : i < (u::l).length := by simpa only [List.length_cons, hlen] using hi
  have he := TerminalSwap.perm (i := 0) (l := u::l) (by simp) hi'
  refine (SlotRows.mem (Nat.mul_pos hu hv)).mpr
    ⟨he.length_eq.trans ?_, he.prod_eq.trans ?_⟩
  · rw [List.length_cons, hlen]
  · rw [List.prod_cons, hp]

theorem mono {u t v j i k : ℕ} {l : List ℕ} (hv : 0 < v)
    (hl : l ∈ rows v j) (hi : i < j+1) (hut : u ≤ t) (hk : k < j+1) :
    entry k (TerminalSwap.swap 0 i (u::l)) ≤ entry k (TerminalSwap.swap 0 i (t::l)) := by
  have hlen := ((SlotRows.mem hv).mp hl).1
  have he (q : ℕ) : entry k (TerminalSwap.swap 0 i (q::l)) =
      entry (Equiv.swap 0 i k) (q::l) :=
    TerminalSwap.entry (by simp)
      (by simpa only [List.length_cons, hlen] using hi)
      (by simpa only [List.length_cons, hlen] using hk)
  rw [he u, he t]
  cases Equiv.swap 0 i k with
  | zero => simpa [entry] using hut
  | succ r => simp only [entry, List.getElem?_cons_succ, le_refl]

end BPSW.FreezeRows

#check @BPSW.FreezeRows.row
#check @BPSW.FreezeRows.mono
#print axioms BPSW.FreezeRows.row
#print axioms BPSW.FreezeRows.mono
