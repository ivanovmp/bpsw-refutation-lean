import BPSW.MasterDiagonal
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

set_option Elab.async false

open scoped BigOperators Classical

namespace BPSW.OrderWeights

variable {G : Type*} [CommGroup G] [Fintype G] [IsCyclic G]

/-- At most n elements of a finite cyclic group have exact order n. -/
theorem card_exact_order_le {n : ℕ} (hn : 0 < n) :
    (Finset.univ.filter (fun g : G => orderOf g = n)).card ≤ n := by
  refine (Finset.card_le_card (t := Finset.univ.filter (fun g : G => g ^ n = 1)) ?_).trans
    (IsCyclic.card_pow_eq_one_le hn)
  intro g hg
  have hOrder := (Finset.mem_filter.mp hg).2
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hOrder ▸ pow_orderOf_eq_one g⟩

omit [IsCyclic G] in
private theorem index_eq_order (g : G) (j : ℕ) : orderOf g - 1 = j ↔ orderOf g = j + 1 := by
  have h := orderOf_pos g
  omega

private theorem inverse_square_step (s : ℝ) (hs : 0 < s) :
    1 / (s + 1) ^ 2 ≤ 1 / s - 1 / (s + 1) := by
  have hs' : 0 < s + 1 := by positivity
  calc
    _ ≤ 1 / (s * (s + 1)) :=
      one_div_le_one_div_of_le (mul_pos hs hs') (by nlinarith only [hs])
    _ = _ := by
      field_simp
      ring

private theorem inverse_square_sum_succ_le (N : ℕ) :
    (∑ j ∈ Finset.range (N + 1), 1 / ((j : ℝ) + 1) ^ 2) ≤ 2 - 1 / ((N : ℝ) + 1) := by
  induction N with
  | zero => norm_num
  | succ N ih =>
    rw [Finset.sum_range_succ, Nat.cast_succ]
    have h := inverse_square_step ((N : ℝ) + 1) (by positivity)
    linarith only [ih, h]

private theorem inverse_square_sum_le (N : ℕ) :
    (∑ j ∈ Finset.range N, 1 / ((j : ℝ) + 1) ^ 2) ≤ 2 := by
  cases N with
  | zero => norm_num
  | succ N => exact (inverse_square_sum_succ_le N).trans (sub_le_self _ (by positivity))

/-- The order weights have total mass at most two, uniformly in the
cardinality of the cyclic group. -/
theorem sum_inv_order_cube_le :
    (∑ g : G, 1 / (orderOf g : ℝ) ^ 3) ≤ 2 := by
  let idx (g : G) := orderOf g - 1
  let S := Finset.range (Fintype.card G)
  have hMaps (g : G) (_ : g ∈ Finset.univ) : idx g ∈ S := by
    have hPos := orderOf_pos g
    have hCard : orderOf g ≤ Fintype.card G := orderOf_le_card_univ
    apply Finset.mem_range.mpr
    dsimp [idx]
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hMaps (fun g => 1 / (orderOf g : ℝ) ^ 3)]
  refine (Finset.sum_le_sum (s := S) (g := fun j : ℕ => 1 / ((j : ℝ) + 1) ^ 2) ?_).trans
    (inverse_square_sum_le _)
  intro j _
  simp only [idx, index_eq_order]
  let F := Finset.univ.filter (fun g : G => orderOf g = j + 1)
  have hCard : (F.card : ℝ) ≤ (j : ℝ) + 1 := by
    exact_mod_cast (card_exact_order_le (G := G) (Nat.succ_pos j))
  calc
    _ = ∑ _g ∈ F, 1 / ((j : ℝ) + 1) ^ 3 := by
      apply Finset.sum_congr rfl
      intro g hg
      rw [show orderOf g = j + 1 from (Finset.mem_filter.mp hg).2, Nat.cast_add, Nat.cast_one]
    _ = (F.card : ℝ) * (1 / ((j : ℝ) + 1) ^ 3) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((j : ℝ) + 1) * (1 / ((j : ℝ) + 1) ^ 3) :=
      mul_le_mul_of_nonneg_right hCard (by positivity)
    _ = _ := by field_simp

/-- At most L² elements of a finite cyclic group have order at most L. -/
theorem card_order_le (L : ℕ) :
    (Finset.univ.filter (fun g : G => orderOf g ≤ L)).card ≤ L ^ 2 := by
  let F := Finset.univ.filter (fun g : G => orderOf g ≤ L)
  let idx (g : G) := orderOf g - 1
  have hMaps (g : G) (hg : g ∈ F) : idx g ∈ Finset.range L := by
    have hp := orderOf_pos g
    have hl := (Finset.mem_filter.mp hg).2
    apply Finset.mem_range.mpr
    dsimp [idx]
    omega
  have hFib : F.card = ∑ j ∈ Finset.range L, (F.filter (fun g => idx g = j)).card := by
    simpa only [Finset.card_eq_sum_ones] using
      (Finset.sum_fiberwise_of_maps_to hMaps (fun _ => (1 : ℕ))).symm
  rw [hFib]
  calc
    _ ≤ ∑ _j ∈ Finset.range L, L := by
      apply Finset.sum_le_sum
      intro j hj
      have hSub : F.filter (fun g => idx g = j) ⊆
          Finset.univ.filter (fun g : G => orderOf g = j + 1) := by
        intro g hg
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (index_eq_order g j).mp (Finset.mem_filter.mp hg).2⟩
      exact (Finset.card_le_card hSub).trans
        ((card_exact_order_le (Nat.succ_pos j)).trans (Nat.succ_le_of_lt (Finset.mem_range.mp hj)))
    _ = _ := by simp [pow_two]

end BPSW.OrderWeights

#check @BPSW.OrderWeights.card_exact_order_le
#check @BPSW.OrderWeights.sum_inv_order_cube_le
#check @BPSW.OrderWeights.card_order_le
#print axioms BPSW.OrderWeights.card_exact_order_le
#print axioms BPSW.OrderWeights.sum_inv_order_cube_le
#print axioms BPSW.OrderWeights.card_order_le
