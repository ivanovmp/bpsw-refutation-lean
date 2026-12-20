import BPSW.SlotTail
import BPSW.MassClosure

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical
open Filter BPSW.MassBox BPSW.MassRough BPSW.MassData BPSW.MassClass BPSW.SlotPrice BPSW.SlotSum

namespace BPSW.SlotClosure


open BPSW.SlotTail BPSW.MassRamp
def TerminalBound : Prop := ∀ᶠ s : ℕ in atTop,
  ∀ r p : ℕ, MassFee.Choice (K s) r p →
    ∃ n : ℕ, ∃ e : ℝ, denom s r p ≤ n ∧ ∀ᶠ m : ℕ in atTop, Terminal s r p n e m

def ExchangeBound : Prop := ∀ᶠ s : ℕ in atTop,
  ∀ r p : ℕ, MassFee.Choice (K s) r p →
    ∀ n : ℕ, ∀ e : ℝ, denom s r p ≤ n → ∃ᶠ m : ℕ in atTop, Exchange s r p n e m

theorem supply (ht : TerminalBound) (hx : ExchangeBound) : MassClosure.Supply := by
  filter_upwards [ht,hx,eventually_ge_atTop 100] with s h1 h2 hs
  have hh : 0 < s := by omega
  obtain ⟨r,p,c⟩ := MassFee.choose (K := K s) (by unfold K; exact Nat.mul_pos (Nat.mul_pos (by decide) hh) hh)
  obtain ⟨n,e,hn,he⟩ := h1 r p c
  refine ⟨r,p,c,?_⟩
  apply ((h2 r p c n e hn).and_eventually (he.and (SlotTail.eventual hs c hn e))).mono
  exact fun _ h => h.2.2 h.2.1 h.1

theorem not_correct_ss (ht : TerminalBound) (hx : ExchangeBound) :
    ¬ ∀ n : ℕ, bpswSS n = true ↔ Nat.Prime n :=
  MassClosure.not_correct_ss (supply ht hx)

end BPSW.SlotClosure

#check @BPSW.SlotClosure.supply
#check @BPSW.SlotClosure.not_correct_ss
#print axioms BPSW.SlotClosure.supply
#print axioms BPSW.SlotClosure.not_correct_ss
