import BPSW.PageAdjacent
import BPSW.PageIndex
import BPSW.PageWidth

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.PageRoot


open Filter BPSW.SlotCut

def Good (s m : ℕ) := ∀ i, ¬SievePage.Exceptional (W s m) (1/(index s m:ℝ)^2) i

theorem frequent {s : ℕ} (hs : 100 ≤ s) :
    ∃ᶠ m : ℕ in atTop, Good s m := by
  rw [frequently_atTop]
  intro m₀
  obtain ⟨v,hv,hg⟩ := frequently_atTop.mp (PageAdjacent.frequent.and_eventually (eventually_ge_atTop 40000)) ((24*s*s)*(m₀+1))
  obtain ⟨m,hm,he⟩ := PageIndex.realize hs m₀ v hv
  refine ⟨m,hm,?_⟩
  unfold Good W
  rw [he]
  exact fun i hi => hg.1 i (PageAdjacent.enlarge le_rfl (PageWidth.scale hg.2) hi)

end BPSW.PageRoot

#check @BPSW.PageRoot.frequent
#print axioms BPSW.PageRoot.frequent
