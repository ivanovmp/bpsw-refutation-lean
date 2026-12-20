import BPSW.OrderWeights
import Mathlib.Algebra.BigOperators.Ring.Finset

set_option Elab.async false
open scoped BigOperators Classical

namespace BPSW.OrderVector

variable {ι : Type*} [Fintype ι] {G : ι → Type*} [∀ i, CommGroup (G i)]
  [∀ i, Fintype (G i)] [∀ i, IsCyclic (G i)]

/-- Bound the number of words with small product of local orders.
The length expenditure is exponential with constant base, independently
of every individual group size. -/
theorem count (S : Finset (∀ i, G i)) {L : ℝ} (hL : 0 ≤ L)
    (h : ∀ z ∈ S, (↑(∏ i, orderOf (z i)) : ℝ) ≤ L) :
    (S.card : ℝ) ≤ L ^ 3 * 2 ^ Fintype.card ι := by
  let w (i : ι) (g : G i) : ℝ := 1 / (orderOf g : ℝ) ^ 3
  have hw (i) (g : G i) : 0 ≤ w i g := by unfold w; positivity
  have total : (∑ z : ∀ i, G i, ∏ i, w i (z i)) ≤ (2 : ℝ) ^ Fintype.card ι := by
    rw [← Fintype.prod_sum w]
    calc
      _ ≤ ∏ _i : ι, (2 : ℝ) := Finset.prod_le_prod
        (fun i _ => Finset.sum_nonneg fun g _ => hw i g)
        (fun i _ => OrderWeights.sum_inv_order_cube_le (G := G i))
      _ = _ := by simp
  have hh (z) (hz : z ∈ S) : (1 : ℝ) ≤ L ^ 3 * ∏ i, w i (z i) := by
    have pos : (0 : ℝ) < ↑(∏ i, orderOf (z i)) := by
      exact_mod_cast (Finset.prod_pos fun i _ => orderOf_pos (z i))
    unfold w
    rw [Finset.prod_div_distrib, Finset.prod_const_one, Finset.prod_pow,
      ← Nat.cast_prod, ← mul_div_assoc, mul_one, le_div_iff₀ (pow_pos pos _), one_mul]
    exact pow_le_pow_left₀ pos.le (h z hz) _
  calc
    _ = ∑ _ ∈ S, (1 : ℝ) := by simp
    _ ≤ ∑ z ∈ S, L ^ 3 * ∏ i, w i (z i) := Finset.sum_le_sum hh
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg hL _)
      refine le_trans ?_ total
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun z _ _ =>
        Finset.prod_nonneg fun i _ => hw i (z i)

/-- A record on forced positions stores only characters of bounded order. -/
theorem records (S : Finset (∀ i, G i)) (L : ℕ)
    (h : ∀ z ∈ S, ∀ i, orderOf (z i) ≤ L) :
    S.card ≤ (L ^ 2) ^ Fintype.card ι := by
  let V (i) := Finset.univ.filter fun g : G i => orderOf g ≤ L
  have sub : S ⊆ Fintype.piFinset V := fun z hz => Fintype.mem_piFinset.mpr fun i =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, h z hz i⟩
  calc
    _ ≤ _ := Finset.card_le_card sub
    _ = ∏ i, (V i).card := Fintype.card_piFinset _
    _ ≤ ∏ _i : ι, L ^ 2 := Finset.prod_le_prod' (fun i _ =>
      OrderWeights.card_order_le (G := G i) L)
    _ = _ := by simp

end BPSW.OrderVector

#check @BPSW.OrderVector.count
#check @BPSW.OrderVector.records
#print axioms BPSW.OrderVector.count
#print axioms BPSW.OrderVector.records
