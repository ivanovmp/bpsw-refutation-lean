import BPSW.MinorChange
import BPSW.MinorMoment

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.MinorGroup


open BPSW.MinorVertex BPSW.MinorArray BPSW.MinorCount BPSW.MinorFlat BPSW.TagChoice
open BPSW.MinorFill BPSW.MinorPad BPSW.MinorCell BPSW.BandFamily BPSW.PairTags
open scoped ComplexConjugate
variable {J b N k v y i m U Y L V : ℕ} {I S T A : Finset ℕ} {P : ℕ → Finset ℕ}
  {D B : ℕ → ℝ} {F : Tests I P (m+1)} {r : ℕ → Tags I P}
open BPSW.MinorGraph BPSW.MinorRoot BPSW.MinorLine
variable {g : MinorRoot.Root} {Z n : ℕ}
open BPSW.MinorPlace BPSW.MinorLabel BPSW.MinorAngular BPSW.MinorWord BPSW.MinorPinned

open BPSW.MinorNormal BPSW.MinorTarget BPSW.MinorChange BPSW.MinorTransfer
theorem moment (hf : Family J b I P) (hL : 0 < L) (hV : 0 < V)
    (hr : ∀ a ∈ tags I P y, product (r a) = a) (i n : ℕ) :
    (ret (MinorFixed.tests J b y) r b y i L V (n+1):ℂ) =
    ∑ g ∈ roots (2^i*2^y*L) V,
      value J b y L V (2^i*2^y*L) i (2^y) n g (tags I P y) r
        (MinorFactor.mass I P (width b+1)) := by
  have hU : 0 < 2^i*2^y*L := by positivity
  have geom (x : Vertex I P (width b+1)) (hx : x ∈ vertices I P (width b+1) (2^i*2^y*L) L V) :
      (2^i*2^y*L ≤ (pos x).1 ∧ (pos x).1 ≤ 16*(2^i*2^y*L)) ∧
      (V < (pos x).2 ∧ (pos x).2 ≤ 2*V) ∧ (pos x).1.Coprime (pos x).2 := by
    obtain ⟨hh,_,hc,hh'⟩ := Finset.mem_filter.mp hx
    exact ⟨hh',Finset.mem_Ioc.mp (Finset.mem_product.mp (Finset.mem_product.mp hh).2).2,hc⟩
  unfold ret K
  rw [MinorPinned.group hU hV geom]
  exact Finset.sum_congr rfl fun g hg => change_root hU hV hg hf hr _ _ _ _ _ _

end BPSW.MinorGroup

#check @BPSW.MinorGroup.moment
#print axioms BPSW.MinorGroup.moment
