import BPSW.TagExchange
import BPSW.MarkClosure

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical
open Filter BPSW.MasterCrt

namespace BPSW.TagClosure


open BPSW.MassBox BPSW.MassData BPSW.MassRamp BPSW.BandFamily BPSW.BoxDyadic BPSW.TagExchange

def Bound : Prop := ∀ᶠ s : ℕ in atTop,
  ∀ r p : ℕ, MassFee.Choice (K s) r p →
    ∀ n : ℕ, ∀ e : ℝ, denom s r p ≤ n → ∃ᶠ d : ℕ in atTop,
      ∃ J : ℕ, Even J ∧ ∃ᶠ m : ℕ in atTop, ∀ I P, Family J (bits s m) I P →
        Square s p (denom s r p) n e d m I P

theorem reduce (h : Bound) : MarkClosure.Bound := by
  filter_upwards [h,eventually_ge_atTop 100] with s h' hs
  intro r p c n e hn
  apply ((h' r p c n e hn).and_eventually (eventually_ge_atTop 8)).mono
  intro d hd
  obtain ⟨J,hJ,hf⟩ := hd.1
  exact TagExchange.reduce hs hd.2 hJ hf

theorem not_correct_ss (h : Bound) :
    ¬ ∀ n : ℕ, bpswSS n = true ↔ Nat.Prime n :=
  MarkClosure.not_correct_ss (reduce h)

end BPSW.TagClosure

#check @BPSW.TagClosure.reduce
#check @BPSW.TagClosure.not_correct_ss
#print axioms BPSW.TagClosure.reduce
#print axioms BPSW.TagClosure.not_correct_ss
