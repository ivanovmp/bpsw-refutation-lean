import BPSW.MinorNormal

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 400000
open scoped BigOperators Classical


namespace BPSW.MinorForward


open BPSW.MinorVertex BPSW.MinorArray BPSW.MinorCount BPSW.MinorFlat BPSW.TagChoice
open BPSW.MinorFill BPSW.MinorPad BPSW.MinorCell BPSW.BandFamily BPSW.PairTags
open scoped ComplexConjugate
variable {J b N k v y i m U Y L V : ℕ} {I S T A : Finset ℕ} {P : ℕ → Finset ℕ}
  {D B : ℕ → ℝ} {F : Tests I P (m+1)} {r : ℕ → Tags I P}
open BPSW.MinorGraph BPSW.MinorRoot BPSW.MinorLine
variable {g : MinorRoot.Root} {Z n : ℕ}
open BPSW.MinorPlace BPSW.MinorLabel BPSW.MinorAngular BPSW.MinorWord BPSW.MinorPinned

open BPSW.MinorNormal BPSW.MinorDatum BPSW.MinorTarget BPSW.MinorRecode

def span (n i Y : ℕ) := 8*(n+1)*(2^i*Y)+2

theorem put (hU : 0 < U) (hV : 0 < V) (hg : g ∈ roots U V)
    (hf : Family J b I P) {x : Vertex I P (width b+1)}
    (hx : x ∈ vertices I P (width b+1) U L V)
    (hc : point g x ∈ clip Z) (ha : allow (MinorFixed.tests J b y) x) :
    encode g x ∈ nodes J b y L V Z U g I P (width b) := by
  have hm : encode g x ∈ places I P (width b+1) U L V Z g :=
    encode_mem hU hV hg hf hx hc
  exact Finset.mem_filter.mpr ⟨hm,(encode_ok hU hV hg J b y x).mp ha⟩

theorem maps (hU : 0 < U) (hV : 0 < V) (hg : g ∈ roots U V)
    (hf : Family J b I P) (hr : ∀ a ∈ A, product (r a) = a)
    (y i L Y n : ℕ) :
    Maps (vertices I P (width b+1) U L V)
      (edges (MinorFixed.tests J b y) r Y i A (Finset.Ioc L (2*L)) (Finset.Ioc V (2*V)))
      (left r) (right r) (endAt pos g)
      (nodes J b y L V (span n i Y) U g I P (width b))
      (arrows r A Y i (clip (span n i Y))) (source r) (target r) finish
      n (encode g) (forward r g) := by
  constructor
  · intro p hp hend l
    obtain ⟨he,hl,ht⟩ := use_iff.mp ((mem_path.mp hp).1 l)
    obtain ⟨h1,h2⟩ := MinorDatum.bound hf hV hr p hp hend l
    have cl := clip_mem hU hV hg hl h1
    have ct := clip_mem hU hV hg ht h2
    obtain ⟨hfl,hft⟩ := (test_iff (MinorFixed.tests J b y) r (p l)).mp (Finset.mem_filter.mp he).2.2.2.2
    refine ⟨use_iff.mpr ⟨forward_mem hU hV hg hr he cl ct,?_,?_⟩,rfl,rfl⟩
    · exact put hU hV hg hf hl cl hfl
    exact put hU hV hg hf ht ct hft
  intro x _ hx
  unfold endAt at hx
  simp only [finish,encode,hx,MinorFrame.back_root hU hV hg]

end BPSW.MinorForward

#check @BPSW.MinorForward.put
#check @BPSW.MinorForward.maps
#print axioms BPSW.MinorForward.put
#print axioms BPSW.MinorForward.maps
