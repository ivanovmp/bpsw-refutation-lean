import BPSW.SignalTransfer
import BPSW.ArcConclusion

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.SignalClosure


open Filter BPSW.MassBox BPSW.MassData BPSW.MassRamp BPSW.BandFamily BPSW.BoxDyadic BPSW.SignalTransfer

def Bound : Prop := ∀ᶠ s : ℕ in atTop,
  ∀ r p : ℕ, MassFee.Choice (K s) r p →
    ∀ n : ℕ, ∀ e : ℝ, denom s r p ≤ n → ∃ᶠ d : ℕ in atTop,
      ∃ J : ℕ, Even J ∧ 1 ≤ J ∧ ∃ᶠ m : ℕ in atTop, ∀ I P, Family J (bits s m) I P →
        Input s p (denom s r p) n e d m I P

theorem reduce (h : Bound) : ArcConclusion.Bound := by
  filter_upwards [h,eventually_ge_atTop 100] with s h' hs
  intro r p c n e hn
  apply ((h' r p c n e hn).and_eventually (eventually_ge_atTop 8)).mono
  intro d hd
  obtain ⟨J,hJ,hpos,hf⟩ := hd.1
  have hp := c.pos
  have hw : 0 < step r p := by unfold step; positivity
  have hs' : 0 < s := by omega
  have hr : 0 < denom s r p := by unfold denom K; positivity
  refine ⟨J,hJ,hpos,?_⟩
  apply (hf.and_eventually (SignalTransfer.reduce hs hd.2 hpos hr p n e)).mono
  intro m hm I P hI
  exact hm.2 I P hI (hm.1 I P hI)

theorem not_correct_ss (h : Bound) :
    ¬ ∀ n : ℕ, bpswSS n = true ↔ Nat.Prime n :=
  ArcConclusion.not_correct_ss (reduce h)

end BPSW.SignalClosure

#check @BPSW.SignalClosure.reduce
#check @BPSW.SignalClosure.not_correct_ss
#print axioms BPSW.SignalClosure.reduce
#print axioms BPSW.SignalClosure.not_correct_ss
