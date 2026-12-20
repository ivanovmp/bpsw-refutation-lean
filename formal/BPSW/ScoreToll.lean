import BPSW.ScoreEstimate
import BPSW.PoolDyadic

set_option Elab.async false
set_option maxHeartbeats 600000
open scoped BigOperators Classical
open ArithmeticFunction

namespace BPSW.ScoreToll

private theorem mid_data {T Z r : ℕ} (hr : r ∈ PrimeInput.mid T Z) :
    r.Prime ∧ T < r ∧ r ≤ Z := by
  obtain ⟨hl, hT⟩ := Finset.mem_filter.mp hr
  obtain ⟨hI, hp⟩ := Finset.mem_filter.mp hl
  exact ⟨hp, hT, (Finset.mem_Icc.mp hI).2⟩

/-- Control the middle-prime contribution using the dyadic von Mangoldt sum. -/
theorem bound {T Z B j : ℕ} (ht : 3 ≤ T) (hb : 1 < B) (hz : Z ≤ 2^j) :
    (∑ r ∈ PrimeInput.mid T Z, ScoreMiddle.toll T B r / ((r : ℝ) - 2)) ≤
      96 * (j : ℝ) / Real.log B := by
  have hB : 0 < Real.log (B : ℝ) := Real.log_pos (by exact_mod_cast hb)
  have hT : 0 ≤ Real.log (T : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ T by omega))
  have hs : (∑ r ∈ PrimeInput.mid T Z, vonMangoldt r / (r : ℝ)) ≤ 12 * (j : ℝ) := by
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (t := Finset.Icc 1 (2^j)) ?_ ?_)
      (PoolDyadic.first j)
    · intro r hr
      have h := mid_data hr
      exact Finset.mem_Icc.mpr ⟨h.1.one_le, h.2.2.trans hz⟩
    · intro r _ _
      exact div_nonneg vonMangoldt_nonneg (Nat.cast_nonneg _)
  calc
    _ ≤ ∑ r ∈ PrimeInput.mid T Z, 2 * (vonMangoldt r / (r : ℝ)) / Real.log B := by
      apply Finset.sum_le_sum
      intro r hr
      have h := mid_data hr
      have hr4 : (4 : ℝ) ≤ r := by exact_mod_cast (show 4 ≤ r by have := h.2.1; omega)
      have hr2 : 0 < (r : ℝ) - 2 := by linarith
      have hr0 : 0 < (r : ℝ) := by linarith
      have hinv : 1 / ((r : ℝ) - 2) ≤ 2 / (r : ℝ) := by
        apply (div_le_div_iff₀ hr2 hr0).2
        linarith
      rw [ScoreMiddle.toll, show (Real.log r - Real.log T) / Real.log B / ((r : ℝ) - 2) =
        (Real.log r - Real.log T) / ((r : ℝ) - 2) / Real.log B by ring,
        vonMangoldt_apply_prime h.1]
      apply div_le_div_of_nonneg_right _ hB.le
      calc
        _ ≤ Real.log r / ((r : ℝ) - 2) :=
          div_le_div_of_nonneg_right (sub_le_self _ hT) hr2.le
        _ = Real.log r * (1 / ((r : ℝ) - 2)) := by ring
        _ ≤ Real.log r * (2 / (r : ℝ)) :=
          mul_le_mul_of_nonneg_left hinv (Real.log_nonneg (by linarith))
        _ = _ := by ring
    _ = (2 * ∑ r ∈ PrimeInput.mid T Z, vonMangoldt r / (r : ℝ)) / Real.log B := by
      rw [Finset.mul_sum, Finset.sum_div]
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ hB.le
      have hj : 0 ≤ (j : ℝ) := Nat.cast_nonneg _
      linarith

end BPSW.ScoreToll

#check @BPSW.ScoreToll.bound
#print axioms BPSW.ScoreToll.bound
