import BPSW.TerminalDistance

import Mathlib.Analysis.SpecificLimits.Normed

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical
open Filter BPSW.SlotRows BPSW.SlotIndex BPSW.TerminalMean BPSW.TerminalClip

namespace BPSW.TerminalConcentration


open BPSW.TerminalMoment BPSW.TerminalDistance
variable {B : ℝ}

theorem small (hB : 0 < B) :
    ∀ᶠ j : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ w : ℕ, μ N w (j+1) (energy (j+1)) ≤ B := by
  let δ := min (B/48) (1/2)
  have hd : 0 < δ := by unfold δ; positivity
  have hu : δ < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hl := sub_nonneg.mpr hu.le
  have hr : 1-δ < 1 := by linarith
  have ht := ((tendsto_self_mul_const_pow_of_lt_one hl hr).add
    (tendsto_pow_atTop_nhds_zero_of_lt_one hl hr)).const_mul 24
  rw [zero_add,mul_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds (half_pos hB))] with j hj
  filter_upwards [second j hd hu] with N hn
  intro w
  have hh : 24 * ((j:ℝ)*(1-δ)^j + (1-δ)^j) < B/2 := hj
  have hd' : δ ≤ B/48 := min_le_left _ _
  refine (hn w).trans ?_
  push_cast
  linarith only [hh,hd']

theorem uniform (hB : 0 < B) :
    ∀ᶠ j : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ w : ℕ,
      μ N w (j+1) (TerminalDistance.dist (j+1)) ≤ j*B := by
  let ε := B/48
  have he : 0 < ε := by unfold ε; positivity
  filter_upwards [small (show 0 < ε*(B/2) by positivity)] with j hj
  filter_upwards [mass j,hj,eventually_ge_atTop 2] with N hn hs hN
  intro w
  have hh := estimate w hN (show 0 < j+1 by omega) he
  rw [Nat.add_sub_cancel] at hh
  refine hh.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  refine (add_le_add (mul_le_mul_of_nonneg_left (hn w) he.le)
    (mul_le_mul_of_nonneg_left (hs w) (show 0 ≤ 1/ε by positivity))).trans ?_
  rw [← mul_assoc (1/ε),div_mul_cancel₀ _ he.ne',one_mul]
  unfold ε
  linarith

end BPSW.TerminalConcentration

#check @BPSW.TerminalConcentration.small
#check @BPSW.TerminalConcentration.uniform
#print axioms BPSW.TerminalConcentration.small
#print axioms BPSW.TerminalConcentration.uniform
