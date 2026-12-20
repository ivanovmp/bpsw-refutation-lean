import BPSW.BoxCount
import BPSW.BoxCharge
import BPSW.BoxTensor

set_option Elab.async false
set_option maxHeartbeats 650000
open scoped BigOperators Classical
open BPSW.MasterCrt BPSW.ScoreError BPSW.BoxPrice BPSW.SievePrimitive BPSW.SieveBands
open BPSW.BoxSplit BPSW.BoxRange BPSW.PrimeInput
set_option exponentiation.threshold 512

namespace BPSW.BoxEstimate

variable {x T Y Z z B H K : ℕ} (b : Data x T Y Z z B H K)

noncomputable def low (D : ℕ) := 2 * (D * BoxWeight.mass b.A b.k)
noncomputable def high (l : ℕ) := 6 * ((b.C:ℝ)^b.k)^2 * (x:ℝ) * ((l:ℝ)+1)^3
noncomputable def loss (D R l : ℕ) :=
  C*R^5*low b D*(top z)^8 + C/R*high b l*(top z)^4

structure Scale (D R l Q : ℕ) : Prop where
  room : 6*b.k ≤ b.L
  small : ∀ a : BoxWeight.Slots b.A b.k, BoxWeight.base a ≤ D
  cut : ∃ k j : ℕ, b.k = k+j ∧ Q^4 < b.L^k ∧ Q^4 < b.L^j
  pos : 0 < R
  power : x ≤ 2^l
  level : Z*z^440 ≤ Q

variable {D R l Q : ℕ}

theorem level_pos (h : Scale b D R l Q) : 0 < Q := by
  have ht := b.ht
  have hy := b.hy
  have hz := b.hz
  have hs := b.hs
  exact lt_of_lt_of_le (Nat.mul_pos (by omega) (pow_pos (by omega) _)) h.level

theorem distribution (h : Scale b D R l Q) :
    budget (mid 3 z) Q (error (Finset.Icc 1 x) (BoxWeight.weight b.A b.k) Q) ≤ loss b D R l := by
  have hx : 0 < x := by have := b.room; omega
  have hz : 1 < z := by have := b.ht; have := b.hy; have := b.hz; have := b.hs; omega
  have ha : 0 ≤ low b D := by
    unfold low BoxWeight.mass
    positivity
  have hb : 0 ≤ high b l := by unfold high; positivity
  refine BoxCharge.budget_bound (ScoreBand.start z).1 hz
    (fun q hq => ((ScoreBand.band le_rfl).mp hq).2.2) h.pos ha hb ?_ ?_
  · intro V hv i hi
    refine (BoxSmall.bound hi hv b.hp h.small x).trans_eq ?_
    unfold low
    ring
  intro V _
  obtain ⟨k,j,hk,hk',hj⟩ := h.cut
  have hu := BoxTensor.bound b.hp b.lo b.hl b.cap b.hc hk' hj hx (level_pos b h) h.power (modulus V)
  unfold high
  rw [hk]
  exact hu

theorem supply (h : Scale b D R l Q) {j : ℕ} (hj : Z ≤ 2^j)
    {N : ℝ} (hc :
      (2^K + Real.log Q / Real.log B) * loss b D R l +
      2 * BoxCount.bulk b * ScoreBand.fee T Y z B K j + N*(b.C:ℝ)^b.k ≤ BoxCount.lower b) :
    ∃ c : CleanSupply.Raw (x+1) T Z B H, N ≤ (c.I.card:ℝ) := by
  obtain ⟨hp,hs⟩ := ScoreBand.start z
  have hq := Real.log_nonneg (by exact_mod_cast level_pos b h : 1 ≤ (Q:ℝ))
  have hb := Real.log_nonneg (by exact_mod_cast b.hb.le : 1 ≤ (B:ℝ))
  exact BoxCount.supply b h.room hj (control _ _ hp hs Q) h.level
    (le_trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (distribution b h)
      (by positivity)) le_rfl) le_rfl) hc)

end BPSW.BoxEstimate

#check @BPSW.BoxEstimate.level_pos
#check @BPSW.BoxEstimate.distribution
#check @BPSW.BoxEstimate.supply
#print axioms BPSW.BoxEstimate.level_pos
#print axioms BPSW.BoxEstimate.distribution
#print axioms BPSW.BoxEstimate.supply
