import BPSW.ScoreResidual
import BPSW.ScoreBand
import BPSW.SieveMain

set_option exponentiation.threshold 512
set_option Elab.async false
set_option maxHeartbeats 650000
open scoped BigOperators Classical
open BPSW.MasterCrt BPSW.ScoreModel BPSW.ScoreSieve BPSW.ScoreCrt BPSW.ScoreMask
open BPSW.ScoreClass BPSW.ShortJoin BPSW.ShortPair BPSW.PrimeInput BPSW.ScoreMiddle
open BPSW.ScoreError BPSW.ScoreEstimate

namespace BPSW.ScoreCertificate

variable {X T Y Z z B H K j Q : ℕ} {S R : Finset ℕ} {E : ℕ → ℝ}

theorem bulk_pos (b : ScoreRaw.Source X T Z B H K S R) : 0 ≤ bulk b := by
  refine Finset.sum_nonneg fun u hu => mul_nonneg (b.pos u hu) ?_
  exact Finset.prod_nonneg fun q _ => by unfold factor; split <;> positivity

theorem fee_pos (T : ℕ) (hb : 1 < B) (Y z K j : ℕ) :
    0 ≤ ScoreBand.fee T Y z B K j := by
  have hh := Real.log_nonneg (by exact_mod_cast hb.le : (1:ℝ) ≤ B)
  have hz := Real.log_nonneg (show (1:ℝ) ≤ (z:ℝ)+1 by
    linarith [Nat.cast_nonneg (α := ℝ) z])
  have hg := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 3)
  unfold ScoreBand.fee ScoreInverse.top
  push_cast
  positivity

theorem supply (b : ScoreRaw.Source X T Z B H K (mid 3 z) (mid T Y))
    (hy : T ≤ Y) (hz : Y ≤ Z) (hs : Z ≤ z) (hj : Z ≤ 2^j)
    (h : Control b.F b.w (mid 3 z) Q E) (hl : Z*z^440 ≤ Q)
    (hv : 0 < b.V) {N : ℝ} (hc :
      (2^K + Real.log Q / Real.log B) * budget (mid 3 z) Q E +
      2 * bulk b * ScoreBand.fee T Y z B K j + N*b.V ≤ ScoreRaw.lower b) :
    ∃ c : CleanSupply.Raw X T Z B H, N ≤ (c.I.card:ℝ) := by
  have ht := b.ht
  have h0 : 1 ≤ z := by omega
  have hq : 1 ≤ Q := le_trans (by
    exact Nat.mul_pos (by omega) (pow_pos h0 _)) hl
  have hi : mid T Z ⊆ mid 3 z := by
    intro q h'
    obtain ⟨hp,lo,up⟩ := (ScoreBand.band ht).mp h'
    exact (ScoreBand.band le_rfl).mpr ⟨hp,ht.trans_lt lo,up.trans hs⟩
  obtain ⟨a,ha,hu⟩ := ScoreMask.uniform b.hp h.hs h0
    (fun q hq => ((ScoreBand.band le_rfl).mp hq).2.2) 218 ⟨109,rfl⟩ (mid T Y)
  have he := SieveMain.fee_le (by decide : 217 ≤ 218)
  have hd : bulk b / (1 - ShortTail.fee 218) ≤ 2 * bulk b := by
    rw [div_le_iff₀ (by linarith only [he])]
    nlinarith only [mul_le_mul_of_nonneg_right he (bulk_pos b)]
  refine ⟨ScoreRaw.raw b ha,ScoreEstimate.size b h.hs ha hu (by linarith only [he]) hi hv ?_⟩
  refine le_trans (add_le_add (add_le_add
    (ScoreResidual.upper b a h hq hl hi) ?_) le_rfl) hc
  exact (mul_le_mul_of_nonneg_left (ScoreBand.bound ht hy hz hs b.hb hj K)
    (div_nonneg (bulk_pos b) (by linarith only [he]))).trans
    (mul_le_mul_of_nonneg_right hd (fee_pos T b.hb Y z K j))

end BPSW.ScoreCertificate

#check @BPSW.ScoreCertificate.bulk_pos
#check @BPSW.ScoreCertificate.fee_pos
#check @BPSW.ScoreCertificate.supply
#print axioms BPSW.ScoreCertificate.bulk_pos
#print axioms BPSW.ScoreCertificate.fee_pos
#print axioms BPSW.ScoreCertificate.supply
