import BPSW.MarginExchange
import BPSW.FreezeClosure

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical
open Filter BPSW.SlotRows BPSW.SlotIndex BPSW.TerminalMean BPSW.TerminalClip

namespace BPSW.MarginClosure


open BPSW.MassBox BPSW.MassData BPSW.MassRamp BPSW.MarginExchange

def Bound : Prop := ∀ᶠ s : ℕ in atTop,
  ∀ r p : ℕ, MassFee.Choice (K s) r p →
    ∀ n : ℕ, ∀ e : ℝ, denom s r p ≤ n → ∃ᶠ d : ℕ in atTop, ∃ᶠ m : ℕ in atTop,
      kept s p (denom s r p) n e d m ≤ 3 * center s m / 512

theorem reduce (h : Bound) : FreezeClosure.Bound := by
  filter_upwards [h,eventually_ge_atTop 100] with s h' hs
  intro r p c n e hn
  have hp := c.pos
  have hw : 0 < step r p := by unfold step; positivity
  have hs' : 0 < s := by omega
  have hr : 0 < denom s r p := by unfold denom K; positivity
  obtain ⟨d,h1,h2⟩ := ((h' r p c n e hn).and_eventually
    (MarginExchange.eventual hs p n e hr)).exists
  apply (h1.and_eventually h2).mono
  intro m hh
  linarith only [hh.1,(abs_le.mp hh.2).2]

theorem not_correct_ss (h : Bound) :
    ¬ ∀ n : ℕ, bpswSS n = true ↔ Nat.Prime n :=
  FreezeClosure.not_correct_ss (reduce h)

end BPSW.MarginClosure

#check @BPSW.MarginClosure.reduce
#check @BPSW.MarginClosure.not_correct_ss
#print axioms BPSW.MarginClosure.reduce
#print axioms BPSW.MarginClosure.not_correct_ss
