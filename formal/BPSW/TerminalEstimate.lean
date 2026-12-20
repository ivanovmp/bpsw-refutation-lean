import BPSW.TerminalChoice
import BPSW.TerminalPair
import BPSW.SlotTail

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical
open Filter BPSW.SlotRows BPSW.SlotIndex BPSW.TerminalMean BPSW.TerminalClip

namespace BPSW.TerminalEstimate


open BPSW.MassBox BPSW.MassData BPSW.SlotSum BPSW.SlotTail BPSW.MassRamp
open BPSW.SlotCenter

variable {s r p : ℕ}

theorem grows (hs : 100 ≤ s) : Tendsto (N s) atTop atTop := by
  refine tendsto_atTop.2 fun a => ?_
  filter_upwards [eventually_ge_atTop (a+1)] with m hm
  have hs' : 0 < s := by omega
  have h : m ≤ BoxDyadic.bits s m := Nat.le_mul_of_pos_left _ (by positivity)
  exact le_trans (show a ≤ BoxDyadic.bits s m - 1 by omega) Nat.lt_two_pow_self.le

theorem terminal (hs : 100 ≤ s) (c : MassFee.Choice (K s) r p) :
    ∃ n : ℕ, ∃ e : ℝ, denom s r p ≤ n ∧ ∀ᶠ m : ℕ in atTop, Terminal s r p n e m := by
  have hp := c.pos
  have hw : 0 < step r p := by unfold step; positivity
  have hs' : 0 < s := by omega
  have hr : 0 < denom s r p := by unfold denom K; positivity
  obtain ⟨hl,hq⟩ := SlotCenter.positive hs
  obtain ⟨n,e,hn,he⟩ := TerminalChoice.choose p hr (show 0 < 1 / (64 * ratio s) by positivity)
  refine ⟨n,e,hn,?_⟩
  filter_upwards [SlotCenter.eventual hs,(grows hs).eventually he] with m hc hh
  obtain ⟨hN,hc,hf⟩ := hc
  have hc' : 0 < center s m := hl.trans_le hc
  have hx : 0 ≤ ratio s * center s m := by positivity
  refine (TerminalPair.bound hN (SlotCut.W s m) n
    (fun i => SlotTelescoping.level e (SlotValue.tests p (denom s r p) i) n)
    (fun i => F s m i - center s m) hx hf).trans ?_
  refine (mul_le_mul_of_nonneg_left (hh (SlotCut.W s m)) hx).trans_eq ?_
  field_simp

end BPSW.TerminalEstimate

#check @BPSW.TerminalEstimate.grows
#check @BPSW.TerminalEstimate.terminal
#print axioms BPSW.TerminalEstimate.grows
#print axioms BPSW.TerminalEstimate.terminal
