import BPSW.TerminalEstimate
import BPSW.SlotClosure

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical
open Filter BPSW.SlotRows BPSW.SlotIndex BPSW.TerminalMean BPSW.TerminalClip

namespace BPSW.TerminalClosure


theorem terminal : SlotClosure.TerminalBound := by
  filter_upwards [eventually_ge_atTop 100] with s hs
  exact fun _ _ c => TerminalEstimate.terminal hs c

theorem not_correct_ss (hx : SlotClosure.ExchangeBound) :
    ¬ ∀ n : ℕ, bpswSS n = true ↔ Nat.Prime n :=
  SlotClosure.not_correct_ss terminal hx

end BPSW.TerminalClosure

#check @BPSW.TerminalClosure.terminal
#check @BPSW.TerminalClosure.not_correct_ss
#print axioms BPSW.TerminalClosure.terminal
#print axioms BPSW.TerminalClosure.not_correct_ss
