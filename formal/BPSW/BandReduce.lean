import BPSW.BandEligible

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical
open Filter 

namespace BPSW.BandReduce


open BPSW.BandFamily BPSW.BoxDyadic BPSW.MassBox BPSW.MarkExchange
variable {K s d p R n : ℕ} {e : ℝ}

theorem supply (hs : 100 ≤ s) (hK : Even K) :
    ∀ᶠ m : ℕ in atTop, ∃ I P, Family K (bits s m) I P := by
  filter_upwards [(StairExchange.grows hs).eventually (BandGrid.grows K 32)] with m h
  exact exists_family hK h

theorem reduce (hs : 100 ≤ s) (hK : Even K)
    (h : ∃ᶠ m : ℕ in atTop, ∀ I P, Family K (bits s m) I P →
      value s p R n e d m I P ≤ center s m / 512) :
    ∃ J : ℕ, ∀ ε : ℝ, 0 < ε → ∃ᶠ m : ℕ in atTop, ∃ I P,
      Eligible s m J ε I P ∧ value s p R n e d m I P ≤ center s m / 512 := by
  refine ⟨K,fun ε he => ?_⟩
  apply (h.and_eventually ((supply hs hK).and (BandEligible.eligible hs K he))).mono
  intro m hm
  obtain ⟨I,P,hf⟩ := hm.2.1
  exact ⟨I,P,hm.2.2 I P hf,hm.1 I P hf⟩

end BPSW.BandReduce

#check @BPSW.BandReduce.supply
#check @BPSW.BandReduce.reduce
#print axioms BPSW.BandReduce.supply
#print axioms BPSW.BandReduce.reduce
