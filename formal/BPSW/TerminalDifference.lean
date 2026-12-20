import BPSW.TerminalPrefix
import BPSW.TerminalTheta

set_option Elab.async false
set_option maxHeartbeats 650000

open scoped BigOperators Classical
open BPSW.TerminalTheta BPSW.TerminalPrefix

namespace BPSW.TerminalDifference

variable {m t j : ℕ} {l a : List ℕ}

theorem prefix_bound {k : ℕ} (hm : 1 < m) (ht : 1 < t)
    (hl : l ∈ SlotRows.rows m j) (ha : a ∈ SlotRows.rows t j) (hk : k ≤ j) :
    |«prefix» m l k - «prefix» t a k| ≤ D m t j l a := by
  have hD : 0 ≤ D m t j l a := Finset.sum_nonneg fun _ _ => abs_nonneg _
  by_cases hk0 : k = 0
  · simpa only [hk0, «prefix», Finset.range_zero, Finset.sum_empty, sub_self, abs_zero] using hD
  by_cases hkj : k = j
  · have hl' : «prefix» m l j = 1 := total hm hl
    have ha' : «prefix» t a j = 1 := total ht ha
    simpa only [hkj, hl', ha', sub_self, abs_zero] using hD
  have hmem : k-1 ∈ Finset.range (j-1) := Finset.mem_range.mpr (by omega)
  have he : k-1+1 = k := by omega
  have hs := Finset.single_le_sum
    (f := fun i => |«prefix» m l (i+1) - «prefix» t a (i+1)|)
    (fun _ _ => abs_nonneg _) hmem
  simpa only [he, D] using hs

theorem bound {i : ℕ} (hm : 1 < m) (ht : 1 < t)
    (hl : l ∈ SlotRows.rows m j) (ha : a ∈ SlotRows.rows t j) (hi : i < j) :
    |θ i m l - θ i t a| ≤ 2*D m t j l a := by
  let d (k : ℕ) := «prefix» m l k - «prefix» t a k
  have h : θ i m l - θ i t a = d (i+1) - d i := by
    simp only [d, «prefix», Finset.sum_range_succ, θ]
    ring
  have hp (k : ℕ) (hk : k ≤ j) : |d k| ≤ D m t j l a := prefix_bound hm ht hl ha hk
  rw [h, sub_eq_add_neg]
  calc
    _ ≤ |d (i+1)| + |-d i| := abs_add_le _ _
    _ = |d (i+1)| + |d i| := by rw [abs_neg]
    _ ≤ D m t j l a + D m t j l a := add_le_add (hp _ hi) (hp _ hi.le)
    _ = _ := by rw [two_mul]

end BPSW.TerminalDifference

#check @BPSW.TerminalDifference.prefix_bound
#check @BPSW.TerminalDifference.bound
#print axioms BPSW.TerminalDifference.prefix_bound
#print axioms BPSW.TerminalDifference.bound
