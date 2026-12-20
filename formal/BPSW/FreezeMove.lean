import BPSW.FreezeOrder

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical
open Filter BPSW.SlotRows BPSW.SlotIndex BPSW.TerminalMean BPSW.TerminalClip

namespace BPSW.FreezeMove


open BPSW.TerminalPrefix BPSW.TerminalLevel BPSW.FreezeOrder
open BPSW.SlotTelescoping BPSW.SlotValue

def Close (m t j : ℕ) (l a : List ℕ) := ∀ k ≤ j,
  |TerminalPrefix.prefix m l k - TerminalPrefix.prefix t a k| ≤ gap m t

variable {m t j i : ℕ} {l a : List ℕ}

theorem close (hm : 1 < m) (hmt : m ≤ t) (hl : l ∈ rows m j) (ha : a ∈ rows t j)
    (he : ∀ i < j, entry i l ≤ entry i a) : Close m t j l a := by
  intro k hk
  exact FreezeOrder.subset hm hmt hl ha he (Finset.range_mono hk)

theorem joined (hm : 1 < m) (ht : 1 < t) (hl : l ∈ rows m (j+1)) (ha : a ∈ rows t (j+1))
    (h : Close m t (j+1) l a) (hi : i < j) : Close m t j (merge i l) (merge i a) := by
  intro k hk
  have hm' : 0 < m := by omega
  have ht' : 0 < t := by omega
  have hl' := ((mem hm').mp hl).1
  have ha' := ((mem ht').mp ha).1
  rw [prefix_merge (by omega : i+1 < l.length) (positive hm' hl),
    prefix_merge (by omega : i+1 < a.length) (positive ht' ha)]
  exact h _ (by split <;> omega)

theorem levels (p : ℕ) {R : ℕ} (e : ℝ) (hR : 0 < R) (hm : 1 < m) (hmt : m ≤ t)
    (hl : l ∈ rows m j) (ha : a ∈ rows t j) (h : Close m t j l a) :
    |level e (tests p R m) j l - level e (tests p R t) j a| ≤ L R R * gap m t := by
  have hc := TerminalLevel.nonneg R R
  have hg := FreezeOrder.nonneg hm hmt
  cases j with
  | zero => simpa [level] using mul_nonneg hc hg
  | succ j =>
    have hd : D m t (j+1) l a ≤ j * gap m t := by
      rw [D,Nat.add_sub_cancel]
      simpa only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] using
        Finset.sum_le_sum (s := Finset.range j) (fun k hk =>
          h (k+1) (Nat.succ_le_succ (Finset.mem_range.mp hk).le))
    refine (TerminalLevel.uniform p e hR hm (hm.trans_le hmt) hl ha).trans ?_
    by_cases hj : j = 0
    · rw [hj,Nat.cast_zero,div_zero]
      exact mul_nonneg hc hg
    refine (div_le_iff₀ (by positivity)).mpr ?_
    rw [mul_assoc,mul_comm (gap m t)]
    exact mul_le_mul_of_nonneg_left hd hc

end BPSW.FreezeMove

#check @BPSW.FreezeMove.close
#check @BPSW.FreezeMove.joined
#check @BPSW.FreezeMove.levels
#print axioms BPSW.FreezeMove.close
#print axioms BPSW.FreezeMove.joined
#print axioms BPSW.FreezeMove.levels
