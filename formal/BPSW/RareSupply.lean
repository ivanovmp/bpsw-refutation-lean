import BPSW.RareDyad
import BPSW.RareSmall
import BPSW.RareLimit
import BPSW.StairExchange

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.RareSupply


open Filter BPSW.BandFamily BPSW.BoxDyadic BPSW.SignalPhase BPSW.ArcTask
open BPSW.ArcGrid BPSW.PairTags BPSW.SignalBound

theorem eventual {s d K : ℕ} (hs : 100 ≤ s) (hd : 0 < d) (hK : 1 ≤ K) (D : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ (I : Finset ℕ) (P : ℕ → Finset ℕ),
      Family K (bits s n) I P → ∀ y, (tags I P y).Nonempty →
      ∀ V, 2^(bits s n/d) ≤ V →
      ∀ (G q : ℕ) [NeZero G] [NeZero q] (r : ℤ) (z : ZMod q),
      let b := bits s n
      (rare b (freq (degree b)) (short G r (period b) (2^y) (tags I P y) z)).card ^ D ≤ V := by
  have ht := StairExchange.grows hs
  filter_upwards [ht.eventually (RareLimit.eventual (RareSmall.C K) 20),
    ht.eventually (eventually_ge_atTop ((D*d)^20+32)),
    ht.eventually (BandGrid.grows K (K+2244))] with n he hb hg
  intro I P h y ha V hv G q hG hq r z b
  have hl : 32 ≤ bits s n := by omega
  obtain ⟨hl₁,hl₂⟩ := RareDyad.bounds hl hK hg h ha
  exact RareLimit.size hd (by omega : (D*d)^20 ≤ bits s n)
    (RareSmall.bound hl hl₁ hl₂ he) (RareDyad.count hl hK hg h r z) hv

end BPSW.RareSupply

#check @BPSW.RareSupply.eventual
#print axioms BPSW.RareSupply.eventual
