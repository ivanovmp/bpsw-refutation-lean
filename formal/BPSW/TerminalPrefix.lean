import BPSW.SlotAxis

set_option Elab.async false
set_option maxHeartbeats 650000

open scoped BigOperators Classical

namespace BPSW.TerminalPrefix

noncomputable def «prefix» (m : ℕ) (l : List ℕ) (k : ℕ) :=
  ∑ i ∈ Finset.range k, Real.log (SlotIndex.entry i l)/Real.log m

noncomputable def D (m t j : ℕ) (l a : List ℕ) :=
  ∑ k ∈ Finset.range (j-1), |«prefix» m l (k+1) - «prefix» t a (k+1)|

private theorem prefix_cons (m q k : ℕ) (l : List ℕ) :
    «prefix» m (q :: l) (k+1) = Real.log q/Real.log m + «prefix» m l k := by
  rw [«prefix», Finset.sum_range_succ', add_comm]
  rfl

theorem prefix_merge {m i k : ℕ} {l : List ℕ} (hi : i+1 < l.length)
    (h : ∀ q ∈ l, 0 < q) :
    «prefix» m (SlotIndex.merge i l) k = «prefix» m l (if k ≤ i then k else k+1) := by
  induction i generalizing l k with
  | zero =>
    match l with
    | [] => simp at hi
    | [_] => simp at hi
    | q :: r :: l =>
      cases k with
      | zero => simp [«prefix»]
      | succ k =>
        have hq : (q:ℝ) ≠ 0 := by exact_mod_cast (h q (by simp)).ne'
        have hr : (r:ℝ) ≠ 0 := by exact_mod_cast (h r (by simp)).ne'
        rw [if_neg (by omega : ¬ k.succ ≤ 0), SlotIndex.merge, prefix_cons,
          prefix_cons, prefix_cons, Nat.cast_mul, Real.log_mul hq hr]
        ring
  | succ i ih =>
    cases k with
    | zero => simp [«prefix»]
    | succ k =>
      cases l with
      | nil => simp at hi
      | cons q l =>
        have hi' : i+1 < l.length := by simp only [List.length_cons] at hi; omega
        have hrec := ih (k := k) hi' (fun r hr => h r (List.mem_cons_of_mem q hr))
        rw [SlotIndex.merge, prefix_cons, hrec]
        by_cases hk : k ≤ i
        · rw [if_pos hk, if_pos (by omega : k.succ ≤ i.succ), prefix_cons]
        · rw [if_neg hk, if_neg (by omega : ¬ k.succ ≤ i.succ), prefix_cons]

private def skip (i k : ℕ) : ℕ := if k < i then k else k+1

private theorem sum_skip {j i : ℕ} (hi : i < j) (F : ℕ → ℝ) :
    (∑ k ∈ Finset.range (j-1), F (skip i k)) =
      ∑ k ∈ (Finset.range j).erase i, F k := by
  refine Finset.sum_bij' (fun k _ => skip i k) (fun k _ => if k < i then k else k-1)
    ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · intro k hk
    have hk' := Finset.mem_range.mp hk
    apply Finset.mem_erase.mpr
    refine ⟨?_, Finset.mem_range.mpr ?_⟩ <;> unfold skip <;> split <;> omega
  · intro k hk
    obtain ⟨hne, hr⟩ := Finset.mem_erase.mp hk
    have hh := Finset.mem_range.mp hr
    apply Finset.mem_range.mpr
    split <;> omega
  · intro k _
    unfold skip
    split_ifs <;> omega
  · intro k hk
    have hn := (Finset.mem_erase.mp hk).1
    unfold skip
    split_ifs <;> omega

theorem sum_merge {m t j : ℕ} {l a : List ℕ} (_hj : 1 ≤ j) (hm : 1 < m) (ht : 1 < t)
    (hl : l ∈ SlotRows.rows m (j+1)) (ha : a ∈ SlotRows.rows t (j+1)) :
    (∑ i ∈ Finset.range j, D m t j (SlotIndex.merge i l) (SlotIndex.merge i a)) =
      ((j:ℝ)-1)*D m t (j+1) l a := by
  have hm' : 0 < m := (by decide : 0 < 1).trans hm
  have ht' : 0 < t := (by decide : 0 < 1).trans ht
  have hll := ((SlotRows.mem hm').mp hl).1
  have hal := ((SlotRows.mem ht').mp ha).1
  let F (k : ℕ) := |«prefix» m l (k+1) - «prefix» t a (k+1)|
  have hrow (i : ℕ) (hi : i ∈ Finset.range j) :
      D m t j (SlotIndex.merge i l) (SlotIndex.merge i a) =
        ∑ k ∈ (Finset.range j).erase i, F k := by
    have hi' := Finset.mem_range.mp hi
    have hml (k : ℕ) := prefix_merge (m := m) (k := k) (by omega : i+1 < l.length) (SlotRows.positive hm' hl)
    have hma (k : ℕ) := prefix_merge (m := t) (k := k) (by omega : i+1 < a.length) (SlotRows.positive ht' ha)
    calc
      _ = ∑ k ∈ Finset.range (j-1), F (skip i k) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [hml, hma]
        by_cases hk : k < i
        · simp only [skip, if_pos hk, F, if_pos (by omega : k+1 ≤ i)]
        · simp only [skip, if_neg hk, F, if_neg (by omega : ¬ k+1 ≤ i)]
      _ = _ := sum_skip hi' F
  have herase (i : ℕ) (hi : i ∈ Finset.range j) :
      (∑ k ∈ (Finset.range j).erase i, F k) = (∑ k ∈ Finset.range j, F k) - F i :=
    (eq_sub_iff_add_eq).mpr (Finset.sum_erase_add _ _ hi)
  have he : D m t (j+1) l a = ∑ k ∈ Finset.range j, F k := by
    simp only [D, Nat.add_sub_cancel, F]
  rw [Finset.sum_congr rfl hrow, Finset.sum_congr rfl herase, Finset.sum_sub_distrib,
    Finset.sum_const, nsmul_eq_mul, Finset.card_range, he]
  ring

end BPSW.TerminalPrefix

#check @BPSW.TerminalPrefix.prefix_merge
#check @BPSW.TerminalPrefix.sum_merge
#print axioms BPSW.TerminalPrefix.prefix_merge
#print axioms BPSW.TerminalPrefix.sum_merge
