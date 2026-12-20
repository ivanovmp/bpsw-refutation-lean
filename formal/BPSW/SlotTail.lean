import BPSW.SlotCut
import BPSW.SlotGrid

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical
open Filter BPSW.MassBox BPSW.MassRough BPSW.MassData BPSW.MassClass BPSW.SlotPrice BPSW.SlotSum

namespace BPSW.SlotTail


open BPSW.SlotCut BPSW.MassRamp
variable {s r p n : ℕ}

def Terminal (s r p n : ℕ) (e : ℝ) (m : ℕ) :=
  centerSum s m (lastTerm p (denom s r p) (W s m) n e) ≤ center s m/64

def Exchange (s r p n : ℕ) (e : ℝ) (m : ℕ) :=
  centerSum s m (shift p (denom s r p) (W s m) n e (C (W s m))) ≤ center s m/64

theorem eventual (hs : 100 ≤ s) (c : MassFee.Choice (K s) r p)
    (hn : denom s r p ≤ n) (e : ℝ) :
    ∀ᶠ m : ℕ in atTop, Terminal s r p n e m → Exchange s r p n e m →
      MassTarget.Correlation s r p m := by
  have hp := c.pos
  have hw : 0 < step r p := by unfold step; positivity
  have hs' : 0 < s := by omega
  have hr : 0 < denom s r p := by unfold denom K; positivity
  obtain ⟨L,A,hA⟩ := SlotSingle.eventual hs e
  obtain ⟨B,hB⟩ := SlotPrice.eventual p n e hs hr
  filter_upwards [SlotGrid.eventual hs c hn,hA,hB,SlotCut.lower hs A,
    SlotCut.lower hs B,SlotCut.small hs L,SlotCut.small hs (step r p)]
    with m hg ha hb ha' hb' hL ht
  have hh : W s m ≤ 2^(m/step r p) :=
    Nat.pow_le_pow_right (by decide) ((Nat.le_div_iff_mul_le hw).mpr ht)
  have he : W s m ^ L ≤ 2^m := by
    rw [W,← pow_mul]; exact Nat.pow_le_pow_right (by decide) hL
  exact fun hl hv => SlotSum.enough (hg _ hh) e (C (W s m)) hl (ha _ ha' he) hv (hb _ hb')

end BPSW.SlotTail

#check @BPSW.SlotTail.eventual
#print axioms BPSW.SlotTail.eventual
