import BPSW.FreezeExchange
import BPSW.TerminalClosure

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical
open Filter BPSW.SlotRows BPSW.SlotIndex BPSW.TerminalMean BPSW.TerminalClip

namespace BPSW.FreezeClosure


open BPSW.MassBox BPSW.MassData BPSW.MassRamp BPSW.FreezeExchange

def Bound : Prop := ∀ᶠ s : ℕ in atTop,
  ∀ r p : ℕ, MassFee.Choice (K s) r p →
    ∀ n : ℕ, ∀ e : ℝ, denom s r p ≤ n → ∃ᶠ m : ℕ in atTop,
      FreezeExchange.compare s p (denom s r p) n e m ≤ center s m / 128

theorem exchange (h : Bound) : SlotClosure.ExchangeBound := by
  filter_upwards [h,eventually_ge_atTop 100] with s h' hs
  intro r p c n e hn
  have hp := c.pos
  have hw : 0 < step r p := by unfold step; positivity
  have hs' : 0 < s := by omega
  have hr : 0 < denom s r p := by unfold denom K; positivity
  apply ((h' r p c n e hn).and_eventually (FreezeExchange.eventual hs p e hr
    (hr.trans_le hn))).mono
  intro m hh
  unfold SlotTail.Exchange
  linarith only [hh.1,(abs_le.mp hh.2).2]

theorem not_correct_ss (h : Bound) :
    ¬ ∀ n : ℕ, bpswSS n = true ↔ Nat.Prime n :=
  TerminalClosure.not_correct_ss (exchange h)

end BPSW.FreezeClosure

#check @BPSW.FreezeClosure.exchange
#check @BPSW.FreezeClosure.not_correct_ss
#print axioms BPSW.FreezeClosure.exchange
#print axioms BPSW.FreezeClosure.not_correct_ss
