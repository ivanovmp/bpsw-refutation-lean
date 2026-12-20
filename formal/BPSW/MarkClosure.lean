import BPSW.MarkExchange
import BPSW.StairClosure

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical
open Filter BPSW.MasterCrt BPSW.ShortCount

namespace BPSW.MarkClosure


open BPSW.MassBox BPSW.MassData BPSW.MassRamp BPSW.MarkExchange

def Bound : Prop := ∀ᶠ s : ℕ in atTop,
  ∀ r p : ℕ, MassFee.Choice (K s) r p →
    ∀ n : ℕ, ∀ e : ℝ, denom s r p ≤ n → ∃ᶠ d : ℕ in atTop,
      ∃ J : ℕ, ∀ ε : ℝ, 0 < ε → ∃ᶠ m : ℕ in atTop, ∃ I P, Eligible s m J ε I P ∧
        value s p (denom s r p) n e d m I P ≤ center s m / 512

theorem reduce (h : Bound) : StairClosure.Bound := by
  filter_upwards [h,eventually_ge_atTop 100] with s h' hs
  intro r p c n e hn
  have hp := c.pos
  have hw : 0 < step r p := by unfold step; positivity
  have hs' : 0 < s := by omega
  have hr : 0 < denom s r p := by unfold denom K; positivity
  apply ((h' r p c n e hn).and_eventually (eventually_ge_atTop 8)).mono
  intro d hd
  obtain ⟨J,hJ⟩ := hd.1
  obtain ⟨ε,he,hu⟩ := MarkExchange.eventual hs hd.2 p n e hr J
  apply ((hJ ε he).and_eventually hu).mono
  intro m hh
  obtain ⟨I,P,hI,hv⟩ := hh.1
  linarith only [hv,(abs_le.mp (hh.2 I P hI)).2]

theorem not_correct_ss (h : Bound) :
    ¬ ∀ n : ℕ, bpswSS n = true ↔ Nat.Prime n :=
  StairClosure.not_correct_ss (reduce h)

end BPSW.MarkClosure

#check @BPSW.MarkClosure.reduce
#check @BPSW.MarkClosure.not_correct_ss
#print axioms BPSW.MarkClosure.reduce
#print axioms BPSW.MarkClosure.not_correct_ss
