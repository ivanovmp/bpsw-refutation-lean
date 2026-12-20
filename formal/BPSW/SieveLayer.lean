import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith

set_option Elab.async false
set_option maxHeartbeats 600000
open scoped BigOperators Classical

namespace BPSW.SieveLayer

/-- A nonnegative multiplier bounded by L costs at most L times
the common bound on the sums over its positive superlevel sets. -/
theorem bound {α β : Type*} (S : Finset α) (T : Finset β) (f : α → β → ℂ) (g : β → ℝ)
    {B L : ℝ} (hB : 0 ≤ B) (hL : 0 ≤ L) (hg : ∀ i ∈ T, 0 ≤ g i ∧ g i ≤ L)
    (h : ∀ t : ℝ, 0 < t → (∑ a ∈ S, ‖∑ i ∈ T with t ≤ g i, f a i‖) ≤ B) :
    (∑ a ∈ S, ‖∑ i ∈ T, (g i : ℂ) * f a i‖) ≤ L * B := by
  generalize hn : (T.filter fun i => 0 < g i).card = n
  induction n using Nat.strong_induction_on generalizing g L with
  | h n ih =>
    let U := T.filter fun i => 0 < g i
    by_cases hU : U.Nonempty
    · let V := U.image g
      have hV : V.Nonempty := hU.image g
      let m := V.min' hV
      obtain ⟨i₀, hi₀, hi₀m⟩ := Finset.mem_image.mp (Finset.min'_mem V hV)
      change g i₀ = m at hi₀m
      obtain ⟨hi₀T, hi₀pos⟩ := Finset.mem_filter.mp hi₀
      have hm : 0 < m := hi₀m ▸ hi₀pos
      have hmL : m ≤ L := hi₀m ▸ (hg i₀ hi₀T).2
      have hm_le (i : β) (hi : i ∈ T) (hgi : 0 < g i) : m ≤ g i :=
        Finset.min'_le V (g i) (Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨hi, hgi⟩, rfl⟩)
      let g' (i : β) := if 0 < g i then g i - m else 0
      have hg' (i : β) (hi : i ∈ T) : 0 ≤ g' i ∧ g' i ≤ L - m := by
        dsimp only [g']
        split
        · rename_i hgi
          exact ⟨sub_nonneg.mpr (hm_le i hi hgi), sub_le_sub_right (hg i hi).2 m⟩
        · exact ⟨le_rfl, sub_nonneg.mpr hmL⟩
      have hsmall : (T.filter fun i => 0 < g' i).card < n := by
        have hsub : (T.filter fun i => 0 < g' i) ⊆ U.erase i₀ := by
          intro i hi
          obtain ⟨hiT, hgi⟩ := Finset.mem_filter.mp hi
          have hPos : 0 < g i := by
            by_contra hn
            have hz : g' i = 0 := if_neg hn
            exact lt_irrefl 0 (hz ▸ hgi)
          refine Finset.mem_erase.mpr ⟨?_, Finset.mem_filter.mpr ⟨hiT, hPos⟩⟩
          rintro rfl
          have hz : g' i = 0 := by
            dsimp only [g']
            rw [if_pos hPos, hi₀m, sub_self]
          exact lt_irrefl 0 (hz ▸ hgi)
        exact (Finset.card_le_card hsub).trans_lt ((Finset.card_erase_lt_of_mem hi₀).trans_le hn.le)
      have hlevel (t : ℝ) (ht : 0 < t) :
          (T.filter fun i => t ≤ g' i) = T.filter fun i => t + m ≤ g i := by
        ext i
        simp only [Finset.mem_filter, and_congr_right_iff]
        intro _
        dsimp only [g']
        by_cases hgi : 0 < g i
        · rw [if_pos hgi]
          exact le_sub_iff_add_le
        · rw [if_neg hgi]
          exact iff_of_false (not_le_of_gt ht) (by linarith)
      have hrec : (∑ a ∈ S, ‖∑ i ∈ T, (g' i : ℂ) * f a i‖) ≤ (L - m) * B := by
        apply ih _ hsmall g' (sub_nonneg.mpr hmL) hg' _ rfl
        intro t ht
        rw [hlevel t ht]
        exact h (t + m) (add_pos ht hm)
      have hsum (a : α) : (∑ i ∈ T, (g i : ℂ) * f a i) =
          (m : ℂ) * (∑ i ∈ T with m ≤ g i, f a i) + (∑ i ∈ T, (g' i : ℂ) * f a i) := by
        rw [Finset.sum_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i hi
        by_cases hgi : 0 < g i
        · have he : (g i : ℂ) = (m : ℂ) + (g' i : ℂ) := by
            rw [← Complex.ofReal_add]
            congr 1
            dsimp only [g']
            rw [if_pos hgi]
            linarith
          rw [if_pos (hm_le i hi hgi), he, add_mul]
        · have hz : g i = 0 := le_antisymm (le_of_not_gt hgi) (hg i hi).1
          have hh : ¬m ≤ g i := by linarith
          rw [if_neg hh]
          simp [g', hz]
      calc
        _ ≤ ∑ a ∈ S, (m * ‖∑ i ∈ T with m ≤ g i, f a i‖ + ‖∑ i ∈ T, (g' i : ℂ) * f a i‖) := by
          apply Finset.sum_le_sum
          intro a _
          rw [hsum]
          refine (norm_add_le _ _).trans_eq ?_
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hm.le]
        _ = m * (∑ a ∈ S, ‖∑ i ∈ T with m ≤ g i, f a i‖) +
            (∑ a ∈ S, ‖∑ i ∈ T, (g' i : ℂ) * f a i‖) := by
          rw [Finset.sum_add_distrib, Finset.mul_sum]
        _ ≤ m * B + (L - m) * B := add_le_add (mul_le_mul_of_nonneg_left (h m hm) hm.le) hrec
        _ = L * B := by rw [← add_mul, show m + (L - m) = L by linarith]
    · have hzero (i : β) (hi : i ∈ T) : g i = 0 := by
        apply le_antisymm _ (hg i hi).1
        exact le_of_not_gt fun hgi => hU ⟨i, Finset.mem_filter.mpr ⟨hi, hgi⟩⟩
      have hs (a : α) : (∑ i ∈ T, (g i : ℂ) * f a i) = 0 :=
        Finset.sum_eq_zero fun i hi => by rw [hzero i hi, Complex.ofReal_zero, zero_mul]
      simp only [hs, norm_zero, Finset.sum_const_zero]
      exact mul_nonneg hL hB

end BPSW.SieveLayer

#check @BPSW.SieveLayer.bound
#print axioms BPSW.SieveLayer.bound
