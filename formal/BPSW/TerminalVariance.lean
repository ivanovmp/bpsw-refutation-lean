import BPSW.TerminalCovariance

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical
open Filter BPSW.SlotRows BPSW.SlotIndex BPSW.TerminalMean BPSW.TerminalClip

namespace BPSW.TerminalVariance


open BPSW.TerminalTheta BPSW.TerminalCovariance BPSW.TerminalMoment

variable {N n k w m : ℕ} {l : List ℕ}

theorem diagonal (hm : 1 < m) (hn : 0 < n) (hl : l ∈ rows m n) :
    ∑ i ∈ Finset.range n, cross n i i m l ≤ energy n m l := by
  have he (i : ℕ) : cross n i i m l =
      θ i m l ^ 2 - (2/n)*x n i m l - (1/(n:ℝ))^2 := by
    unfold cross x
    ring
  simp only [he,Finset.sum_sub_distrib,← Finset.mul_sum,centered hm hn hl,
    mul_zero,sub_zero,energy]
  exact sub_le_self _ (Finset.sum_nonneg fun _ _ => sq_nonneg _)

noncomputable def dev (n k : ℕ) : Func := fun m l => ∑ i ∈ Finset.range k, x n i m l

theorem partial_bound (w : ℕ) (hN : 2 ≤ N) (hn : 0 < n) (hk : k ≤ n) :
    μ N w n (fun m l => dev n k m l ^ 2) ≤ μ N w n (energy n) := by
  have hdiag : μ N w n (fun m l => ∑ i ∈ Finset.range k, cross n i i m l) ≤
      μ N w n (energy n) := by
    refine TerminalMean.mono hN fun m hm l hl => ?_
    have := (Finset.mem_Ioc.mp hm).1
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hk)
      (fun i _ _ => mul_self_nonneg _)).trans (diagonal (by omega) hn hl)
  refine le_trans ?_ hdiag
  have he (m : ℕ) (l : List ℕ) :
      dev n k m l ^ 2 = ∑ i ∈ Finset.range k, ∑ j ∈ Finset.range k, cross n i j m l := by
    simp only [dev,sq,Finset.sum_mul,Finset.mul_sum,cross]
    exact Finset.sum_comm
  simp only [he,TerminalMean.sum]
  refine Finset.sum_le_sum fun i hi => ?_
  have hi' := (Finset.mem_range.mp hi).trans_le hk
  calc
    _ ≤ ∑ j ∈ Finset.range k, if i = j then μ N w n (cross n i i) else 0 := by
      refine Finset.sum_le_sum fun j hj => ?_
      split
      · next h => subst j; exact le_rfl
      · next h => exact negative w hN hi' ((Finset.mem_range.mp hj).trans_le hk) h
    _ = _ := by simp [hi]

end BPSW.TerminalVariance

#check @BPSW.TerminalVariance.diagonal
#check @BPSW.TerminalVariance.partial_bound
#print axioms BPSW.TerminalVariance.diagonal
#print axioms BPSW.TerminalVariance.partial_bound
