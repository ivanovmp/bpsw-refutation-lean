import BPSW.FreezeControl
import BPSW.ShiftTriangle
import BPSW.SlotLevel

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical
open Filter BPSW.SlotRows BPSW.SlotIndex BPSW.TerminalMean BPSW.TerminalClip

namespace BPSW.FreezeKernel


open BPSW.FreezeOrder BPSW.FreezeControl BPSW.SlotTelescoping BPSW.SlotValue
open BPSW.TerminalLevel BPSW.TerminalTheta BPSW.ShiftKernel BPSW.ShiftTriangle

noncomputable def A (R n : ℕ) (e : ℝ) := SlotLevel.cap R n e + L R R

variable {m t j i n R : ℕ} {l a : List ℕ}

theorem pos (R n : ℕ) (e : ℝ) : 0 ≤ A R n e := by
  have hc := TerminalLevel.nonneg R R
  unfold A SlotLevel.cap
  positivity

theorem value (p : ℕ) (e : ℝ) (hR : 0 < R) (hm : 1 < m) (hmt : m ≤ t)
    (hj : j ≤ n) (hl : l ∈ rows m j) (ha : a ∈ rows t j) (h : FreezeMove.Close m t j l a) :
    Holds (gap m t) (A R n e) (level e (tests p R m) j l) (level e (tests p R t) j a) := by
  have hc : SlotLevel.cap R n e ≤ A R n e := le_add_of_nonneg_right (TerminalLevel.nonneg R R)
  have he : L R R ≤ A R n e := le_add_of_nonneg_left (by unfold SlotLevel.cap; positivity)
  have h1 := ((mem (show 0 < m by omega)).mp hl).1
  have h2 := ((mem (show 0 < t by omega)).mp ha).1
  exact ⟨(SlotLevel.bound e hR hj h1).trans hc,(SlotLevel.bound e hR hj h2).trans hc,
    (FreezeMove.levels p e hR hm hmt hl ha h).trans
      (mul_le_mul_of_nonneg_right he (FreezeOrder.nonneg hm hmt))⟩

theorem theta (hm : 1 < m) (hmt : m ≤ t) (hl : l ∈ rows m j) (ha : a ∈ rows t j)
    (he : ∀ k < j, entry k l ≤ entry k a) (hi : i < j) :
    Holds (gap m t) 1 (θ i m l) (θ i t a) := by
  obtain ⟨h1,h2⟩ := TerminalTheta.range hm hl hi
  obtain ⟨h3,h4⟩ := TerminalTheta.range (hm.trans_le hmt) ha hi
  refine ⟨by rwa [abs_of_nonneg h1],by rwa [abs_of_nonneg h3],?_⟩
  simpa only [Finset.sum_singleton,one_mul] using FreezeOrder.subset hm hmt hl ha he
    (Finset.singleton_subset_iff.mpr (Finset.mem_range.mpr hi))

theorem kernel (p : ℕ) (e : ℝ) (hR : 0 < R) (hm : 1 < m) (hmt : m ≤ t)
    (hj : j+1 ≤ n) (hl : l ∈ rows m (j+1)) (ha : a ∈ rows t (j+1))
    (he : ∀ k < j+1, entry k l ≤ entry k a) (hi : i < j+1) :
    Holds (gap m t) (3*A R n e) (Ktest p R n e m j i l) (Ktest p R n e t j i a) := by
  have hc := pos R n e
  have hg := FreezeOrder.nonneg hm hmt
  have hh := FreezeMove.close hm hmt hl ha he
  rw [show 3*A R n e = 2*1*A R n e + A R n e by ring]
  unfold Ktest ShiftKernel.kernel Utest Vtest
  apply FreezeControl.sub
  · by_cases hn : j+1 < n
    · rw [if_pos hn,if_pos hn]
      exact FreezeControl.prod (theta hm hmt hl ha he hi) (value p e hR hm hmt hj hl ha hh)
    rw [if_neg hn,if_neg hn]
    exact FreezeControl.zero hg (by positivity)
  · by_cases h : i = 0
    · rw [if_pos h,if_pos h]
      exact FreezeControl.zero hg hc
    rw [if_neg h,if_neg h]
    have hi' : i-1 < j := by omega
    have ht := hm.trans_le hmt
    exact FreezeControl.div (value p e hR hm hmt (by omega : j ≤ n)
      (TerminalAverage.merged hm hl hi') (TerminalAverage.merged ht ha hi')
      (FreezeMove.joined hm ht hl ha hh hi')) (by exact_mod_cast (show 1 ≤ j by omega))

end BPSW.FreezeKernel

#check @BPSW.FreezeKernel.pos
#check @BPSW.FreezeKernel.value
#check @BPSW.FreezeKernel.theta
#check @BPSW.FreezeKernel.kernel
#print axioms BPSW.FreezeKernel.pos
#print axioms BPSW.FreezeKernel.value
#print axioms BPSW.FreezeKernel.theta
#print axioms BPSW.FreezeKernel.kernel
