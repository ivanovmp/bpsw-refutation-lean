import BPSW.HitPool
import Mathlib.Tactic.Ring

set_option Elab.async false
set_option maxHeartbeats 600000
open scoped BigOperators Classical

namespace BPSW.PoolTrim

variable {ι : Type*}

noncomputable def common (w : ι → Finset ℕ) (i j : ι) :=
  ∏ r ∈ w i ∩ w j, (r : ℝ)

noncomputable def row (W : Finset ι) (w : ι → Finset ℕ) (i : ι) :=
  ∑ j ∈ W, common w i j

noncomputable def weight (W : Finset ι) (w : ι → Finset ℕ) :=
  ∑ i ∈ W, row W w i

private theorem common_nonneg (w : ι → Finset ℕ) (i j : ι) : 0 ≤ common w i j :=
  Finset.prod_nonneg fun r _ => Nat.cast_nonneg r

private theorem mem_fibre {W : Finset ι} {w : ι → Finset ℕ} {r : ℕ} {i : ι} :
    i ∈ HitSpread.fibre w W r ↔ i ∈ W ∧ r ∈ w i := by
  simp only [HitSpread.fibre, Finset.mem_filter]

private theorem links_le_row {W : Finset ι} {w : ι → Finset ℕ}
    (hw : ∀ i ∈ W, ∀ r ∈ w i, 0 < r) {i : ι} (hi : i ∈ W) {r : ℕ} (hr : r ∈ w i) :
    (HitPool.links W w r : ℝ)*r ≤ row W w i := by
  let V := HitSpread.fibre w W r
  calc
    _ = ∑ _j ∈ V, (r : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, HitPool.links]
    _ ≤ ∑ j ∈ V, common w i j := by
      apply Finset.sum_le_sum
      intro j hj
      have hjr := (mem_fibre.mp hj).2
      have hmem : r ∈ w i ∩ w j := Finset.mem_inter.mpr ⟨hr,hjr⟩
      have hOne (s : ℕ) (hs : s ∈ w i ∩ w j) : (1 : ℝ) ≤ s := by
        exact_mod_cast (show 1 ≤ s from hw i hi s (Finset.mem_inter.mp hs).1)
      rw [common, ← Finset.prod_erase_mul _ _ hmem]
      exact le_mul_of_one_le_left (Nat.cast_nonneg _) (Finset.one_le_prod
        (fun s hs => hOne s (Finset.mem_of_mem_erase hs)))
    _ ≤ row W w i := Finset.sum_le_sum_of_subset_of_nonneg
      (fun j hj => (mem_fibre.mp hj).1) (fun j _ _ => common_nonneg w i j)

theorem trim {W : Finset ι} {w : ι → Finset ℕ} {G : ℝ} (hn : 0 < W.card)
    (hw : ∀ i ∈ W, ∀ r ∈ w i, 0 < r) (hg : 0 < G)
    (hc : 4*weight W w ≤ G*(W.card : ℝ)^2) :
    ∃ U ⊆ W, 3*W.card ≤ 4*U.card ∧
      ∀ r : ℕ, (HitPool.links U w r : ℝ)*r ≤ (2*G)*U.card := by
  let U := W.filter fun i => row W w i ≤ G * W.card
  let V := W.filter fun i => ¬ row W w i ≤ G * W.card
  have hU : U ⊆ W := Finset.filter_subset _ _
  have hV : V ⊆ W := Finset.filter_subset _ _
  have hPartition : U.card + V.card = W.card := Finset.card_filter_add_card_filter_not _
  have hRows : (V.card : ℝ)*(G*(W.card : ℝ)) ≤ weight W w := by
    calc
      _ = ∑ _i ∈ V, G*(W.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ i ∈ V, row W w i := by
        exact Finset.sum_le_sum fun i hi => (lt_of_not_ge (Finset.mem_filter.mp hi).2).le
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hV fun i _ _ =>
        Finset.sum_nonneg fun j _ => common_nonneg w i j
  have hMul : (4*(V.card : ℝ))*(G*(W.card : ℝ)) ≤ (W.card : ℝ)*(G*(W.card : ℝ)) := by
    calc
      _ = 4*((V.card : ℝ)*(G*(W.card : ℝ))) := by ring
      _ ≤ 4*weight W w := mul_le_mul_of_nonneg_left hRows (by norm_num)
      _ ≤ G*(W.card : ℝ)^2 := hc
      _ = _ := by ring
  have hBad : 4*V.card ≤ W.card := by
    exact_mod_cast le_of_mul_le_mul_right hMul (mul_pos hg (Nat.cast_pos.mpr hn))
  have hKeep : 3*W.card ≤ 4*U.card := by omega
  have hTwice : (W.card : ℝ) ≤ 2*(U.card : ℝ) := by
    exact_mod_cast (show W.card ≤ 2*U.card by omega)
  refine ⟨U,hU,hKeep,?_⟩
  intro r
  by_cases hCarrier : (HitSpread.fibre w U r).Nonempty
  · obtain ⟨i,hi⟩ := hCarrier
    obtain ⟨hiU,hir⟩ := mem_fibre.mp hi
    have hMon : HitPool.links U w r ≤ HitPool.links W w r := by
      apply Finset.card_le_card
      intro j hj
      obtain ⟨hjU,hjr⟩ := mem_fibre.mp hj
      exact mem_fibre.mpr ⟨hU hjU,hjr⟩
    calc
      _ ≤ (HitPool.links W w r : ℝ)*r :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hMon) (Nat.cast_nonneg _)
      _ ≤ row W w i := links_le_row hw (hU hiU) hir
      _ ≤ G*W.card := (Finset.mem_filter.mp hiU).2
      _ ≤ G*(2*(U.card : ℝ)) := mul_le_mul_of_nonneg_left hTwice hg.le
      _ = _ := by ring
  · have hZero : HitPool.links U w r = 0 :=
      Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hCarrier)
    rw [hZero, Nat.cast_zero, zero_mul]
    positivity

end BPSW.PoolTrim

#check @BPSW.PoolTrim.trim
#print axioms BPSW.PoolTrim.trim
