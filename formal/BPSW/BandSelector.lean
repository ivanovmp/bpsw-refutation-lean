import BPSW.BandEligible
import BPSW.StairSelector

set_option Elab.async false
set_option maxHeartbeats 650000

open scoped BigOperators
open Filter BPSW.BoxDyadic BPSW.BandFamily

namespace BPSW.BandSelector

theorem eventual {s : ℕ} (hs : 100 ≤ s) (K : ℕ) :
    ∀ᶠ m : ℕ in atTop, ∀ I P, Family K (bits s m) I P →
      ∀ f : ℕ → ℕ, (∀ i ∈ I, f i ∈ P i) → ∀ z : ℕ,
        StairSelector.G0 s m ((∏ i ∈ I, f i) * z) = StairSelector.G0 s m z := by
  filter_upwards [BandEligible.eligible hs K (by norm_num : (0 : ℝ) < 1),
    SlotCut.small hs 1,
    (StairExchange.grows hs).eventually (eventually_ge_atTop (400 : ℕ))] with m he hsmall hb
  intro I P h f hf z
  have hw : SlotCut.W s m ≤ 2 ^ left s m := by
    have him : SlotCut.index s m ≤ m := by simpa only [mul_one] using hsmall
    have hml : m ≤ left s m :=
      Nat.le_mul_of_pos_left _ (show 0 < 12*s-9 by omega)
    exact Nat.pow_le_pow_right (by decide) (him.trans hml)
  have hlarge : 120120 ≤ (bits s m)^2 :=
    (by decide : 120120 ≤ (400:ℕ)^2).trans (Nat.pow_le_pow_left hb 2)
  have hlabel (i : ℕ) (hi : i ∈ I) :
      (f i).Prime ∧ (bits s m)^2 < f i ∧ f i ≤ SlotCut.W s m :=
    (he I P h).2.2 i hi (f i) (hf i hi)
  apply StairSelector.invariant (h.sign f hf)
  · apply Nat.coprime_prod_left_iff.mpr
    intro i hi
    apply (hlabel i hi).1.coprime_iff_not_dvd.mpr
    intro hd
    exact (not_le_of_gt (hlarge.trans_lt (hlabel i hi).2.1))
      (Nat.le_of_dvd (by decide : 0 < 120120) hd)
  · intro q hq
    have hqi := Finset.mem_filter.mp hq
    have hqMin := (Finset.mem_Ioc.mp hqi.1).1
    apply Nat.coprime_prod_left_iff.mpr
    intro i hi
    have hfi := hlabel i hi
    have hneq : f i ≠ q := ne_of_lt (hfi.2.2.trans_lt (hw.trans_lt hqMin))
    apply hfi.1.coprime_iff_not_dvd.mpr
    intro hd
    exact hneq ((Nat.dvd_prime hqi.2).mp hd |>.resolve_left hfi.1.ne_one)

end BPSW.BandSelector

#check @BPSW.BandSelector.eventual
#print axioms BPSW.BandSelector.eventual
