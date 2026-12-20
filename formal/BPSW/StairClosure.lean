import BPSW.StairExchange
import BPSW.MarginClosure

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical
open Filter BPSW.SlotRows BPSW.SlotIndex BPSW.TerminalMean BPSW.TerminalClip

namespace BPSW.StairClosure


open BPSW.MassBox BPSW.MassData BPSW.MassRamp BPSW.StairExchange

def Bound : Prop := ∀ᶠ s : ℕ in atTop,
  ∀ r p : ℕ, MassFee.Choice (K s) r p →
    ∀ n : ℕ, ∀ e : ℝ, denom s r p ≤ n → ∃ᶠ d : ℕ in atTop, ∃ᶠ m : ℕ in atTop,
      value s p (denom s r p) n e d m ≤ center s m / 256

theorem reduce (h : Bound) : MarginClosure.Bound := by
  filter_upwards [h,eventually_ge_atTop 100] with s h' hs
  intro r p c n e hn
  have hp := c.pos
  have hw : 0 < step r p := by unfold step; positivity
  have hs' : 0 < s := by omega
  have hr : 0 < denom s r p := by unfold denom K; positivity
  apply ((h' r p c n e hn).and_eventually (eventually_ge_atTop 8)).mono
  intro d hd
  apply (hd.1.and_eventually (StairExchange.eventual hs hd.2 p n e hr)).mono
  intro m hh
  linarith only [hh.1,(abs_le.mp hh.2).2]

theorem not_correct_ss (h : Bound) :
    ¬ ∀ n : ℕ, bpswSS n = true ↔ Nat.Prime n :=
  MarginClosure.not_correct_ss (reduce h)

end BPSW.StairClosure

#check @BPSW.StairClosure.reduce
#check @BPSW.StairClosure.not_correct_ss
#print axioms BPSW.StairClosure.reduce
#print axioms BPSW.StairClosure.not_correct_ss
