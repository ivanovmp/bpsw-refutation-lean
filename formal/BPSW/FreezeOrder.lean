import BPSW.TerminalLevel

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical
open Filter BPSW.SlotRows BPSW.SlotIndex BPSW.TerminalMean BPSW.TerminalClip

namespace BPSW.FreezeOrder


open BPSW.TerminalTheta

noncomputable def gap (m t : ℕ) := (Real.log t - Real.log m) / Real.log t

variable {m t j : ℕ} {l a : List ℕ}

theorem nonneg (hm : 1 < m) (hmt : m ≤ t) : 0 ≤ gap m t := by
  have ht := Real.log_pos (by exact_mod_cast hm.trans_le hmt : 1 < (t:ℝ))
  exact div_nonneg (sub_nonneg.mpr (Real.log_le_log (by positivity)
    (Nat.cast_le.mpr hmt))) ht.le

theorem subset (hm : 1 < m) (hmt : m ≤ t) (hl : l ∈ rows m j) (ha : a ∈ rows t j)
    (he : ∀ i < j, entry i l ≤ entry i a) {S : Finset ℕ} (hS : S ⊆ Finset.range j) :
    |(∑ i ∈ S, θ i m l) - (∑ i ∈ S, θ i t a)| ≤ gap m t := by
  have hm' := Real.log_pos (by exact_mod_cast hm : 1 < (m:ℝ))
  have ht := Real.log_pos (by exact_mod_cast hm.trans_le hmt : 1 < (t:ℝ))
  let d (i : ℕ) := Real.log (entry i a) - Real.log (entry i l)
  have hd (i : ℕ) (hi : i ∈ Finset.range j) : 0 ≤ d i := by
    have h := Finset.mem_range.mp hi
    have hp := Nat.pos_of_mem_divisors (SlotDivisors.member (show 0 < m by omega) hl h)
    exact sub_nonneg.mpr (Real.log_le_log (by positivity) (Nat.cast_le.mpr (he i h)))
  have hp := Finset.sum_nonneg (s := S) (fun i hi => hd i (hS hi))
  have hu : ∑ i ∈ S, d i ≤ Real.log t - Real.log m := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg hS (fun i hi _ => hd i hi)).trans_eq ?_
    unfold d
    rw [Finset.sum_sub_distrib,SlotAxis.log_sum (by omega : 0 < t) ha,
      SlotAxis.log_sum (by omega : 0 < m) hl]
  have h0 (i : ℕ) (hi : i ∈ Finset.range j) : 0 ≤ θ i m l :=
    (TerminalTheta.range hm hl (Finset.mem_range.mp hi)).1
  have hy : 0 ≤ ∑ i ∈ S, θ i m l := Finset.sum_nonneg fun i hi => h0 i (hS hi)
  have hz : ∑ i ∈ S, θ i m l ≤ 1 :=
    (Finset.sum_le_sum_of_subset_of_nonneg hS (fun i hi _ => h0 i hi)).trans_eq (total hm hl)

  have heq : ((∑ i ∈ S, θ i m l) - (∑ i ∈ S, θ i t a)) * Real.log t =
      (∑ i ∈ S, θ i m l) * (Real.log t - Real.log m) - ∑ i ∈ S, d i := by
    unfold θ d
    rw [← Finset.sum_div,← Finset.sum_div,Finset.sum_sub_distrib,
      sub_mul,div_mul_cancel₀ _ ht.ne',mul_sub,div_mul_cancel₀ _ hm'.ne']
    ring
  have hab (x : ℝ) : |x| * Real.log t = |x * Real.log t| := by rw [abs_mul,abs_of_pos ht]
  rw [gap,le_div_iff₀ ht,hab,heq]
  have hw := hp.trans hu
  have h1 := mul_nonneg hy hw
  have h2 := mul_le_mul_of_nonneg_right hz hw
  rw [abs_le]
  constructor <;> linarith only [h1,h2,hp,hu]

end BPSW.FreezeOrder

#check @BPSW.FreezeOrder.nonneg
#check @BPSW.FreezeOrder.subset
#print axioms BPSW.FreezeOrder.nonneg
#print axioms BPSW.FreezeOrder.subset
