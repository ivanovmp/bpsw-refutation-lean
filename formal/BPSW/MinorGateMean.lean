import BPSW.MinorOwnMean

set_option Elab.async false

open scoped BigOperators Classical

namespace BPSW.MinorGateMean

open MinorSwapMean (World splice ave)
open MinorOrbit (pair sqNorm)

variable {P S : Finset ℕ}

/-- Keeping a cylinder of prescribed coordinates after averaging costs its
relative mass. A second gate can stay inside the norm if it is unchanged
by resampling those coordinates. -/
theorem bound (hS : S ⊆ P) (ω₀ : World P) (f : World P → ℂ) (I L : World P → Prop)
    (hI : ∀ w, I w → (∀ p : ↥P, p.val ∈ S → w p = ω₀ p) ∧ L w)
    (hL : ∀ w v, L (splice S w v) ↔ L w) :
    sqNorm (fun w => if I w then ave S f w else 0) ≤
      (∏ p ∈ S, 1/((p:ℝ)+1))*sqNorm (fun w => if L w then f w else 0) := by
  let H (w : World P) := if I w then ave S f w else 0
  let F (w : World P) := if L w then f w else 0
  have hH (w : World P) (hw : H w ≠ 0) : ∀ p : ↥P, p.val ∈ S → w p = ω₀ p := by
    by_cases hi : I w
    · exact (hI w hi).1
    · exact (hw (if_neg hi)).elim
  have hrestore (w : World P) (hw : L w) : ave S F w = ave S f w := by
    apply congrArg (fun z : ℂ => z / (Fintype.card (World P):ℂ))
    refine Finset.sum_congr rfl fun v _ => ?_
    exact if_pos ((hL w v).mpr hw)
  have hpair : pair H (ave S F) = (sqNorm H:ℂ) := by
    rw [← MinorDifference.pair_self]
    unfold pair
    refine Finset.sum_congr rfl fun w _ => ?_
    by_cases hw : I w
    · rw [hrestore w (hI w hw).2]
      simp only [H, if_pos hw]
    · simp only [H, if_neg hw, map_zero, zero_mul]
  have hc := MinorDifference.cs (ave S H) F
  rw [MinorSwapMean.self, hpair, Complex.norm_real, Real.norm_of_nonneg (MinorDifference.squared H),
    MinorOwnMean.sqNorm_eq hS ω₀ H hH] at hc
  change sqNorm H ≤ (∏ p ∈ S, 1/((p:ℝ)+1))*sqNorm F
  by_cases hh : 0 < sqNorm H
  · apply le_of_mul_le_mul_right _ hh
    rw [← pow_two, mul_right_comm _ (sqNorm F) (sqNorm H)]
    exact hc
  · have hzero : sqNorm H = 0 :=
      le_antisymm (le_of_not_gt hh) (MinorDifference.squared H)
    rw [hzero]
    exact mul_nonneg (Finset.prod_nonneg fun p _ => by positivity) (MinorDifference.squared F)

end BPSW.MinorGateMean

#check @BPSW.MinorGateMean.bound
#print axioms BPSW.MinorGateMean.bound
