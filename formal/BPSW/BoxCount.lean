import BPSW.BoxBulk

set_option Elab.async false
set_option exponentiation.threshold 512
set_option maxHeartbeats 650000
open scoped BigOperators Classical
open BPSW.MasterCrt BPSW.BoxWeight BPSW.BoxRange BPSW.PrimeInput BPSW.ScoreError

namespace BPSW.BoxCount

variable {x T Y Z z B H K : ℕ} (b : Data x T Y Z z B H K)

noncomputable def lower := ∑ p ∈ primes x, weight b.A b.k (p-1)
noncomputable def bulk := Real.exp 7 * x * mass b.A b.k

theorem upper (hk : 6*b.k ≤ b.L) :
    ScoreEstimate.bulk (source b) ≤ bulk b :=
  BoxBulk.total (ScoreBand.start z).1 b.hp b.lo (by have := b.hl; omega) hk x

theorem supply {Q j : ℕ} {E : ℕ → ℝ} (hk : 6*b.k ≤ b.L) (hj : Z ≤ 2^j)
    (h : Control (Finset.Icc 1 x) (weight b.A b.k) (mid 3 z) Q E) (hl : Z*z^440 ≤ Q)
    {N : ℝ} (hc :
      (2^K + Real.log Q / Real.log B) * budget (mid 3 z) Q E +
      2 * bulk b * ScoreBand.fee T Y z B K j + N*(b.C:ℝ)^b.k ≤ lower b) :
    ∃ c : CleanSupply.Raw (x+1) T Z B H, N ≤ (c.I.card:ℝ) := by
  refine ScoreCertificate.supply (source b) b.hy b.hz b.hs hj h hl (positive b) ?_
  exact le_trans (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (upper b hk) (by norm_num))
      (ScoreCertificate.fee_pos T b.hb Y z K j))) le_rfl) hc

end BPSW.BoxCount

#check @BPSW.BoxCount.upper
#check @BPSW.BoxCount.supply
#print axioms BPSW.BoxCount.upper
#print axioms BPSW.BoxCount.supply
