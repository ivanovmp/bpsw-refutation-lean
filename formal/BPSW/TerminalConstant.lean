import BPSW.SlotTelescoping

set_option Elab.async false
set_option maxHeartbeats 650000

open scoped BigOperators Classical
open BPSW.SlotJoin BPSW.SlotTelescoping

namespace BPSW.TerminalConstant

theorem translate (e : ℝ) (g : ℕ → SlotReplace.Test) (j : ℕ) (l : List ℕ) :
    level e g (j+1) l = level 0 g (j+1) l - e := by
  induction j generalizing l with
  | zero => simp [level]
  | succ j ih =>
    change avg (j+1) (level e g (j+1)) l + g (j+2) l =
      avg (j+1) (level 0 g (j+1)) l + g (j+2) l - e
    unfold avg
    simp only [ih, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_range]
    rw [sub_div, mul_div_cancel_left₀ _ (by positivity)]
    ring

end BPSW.TerminalConstant

#check @BPSW.TerminalConstant.translate
#print axioms BPSW.TerminalConstant.translate
