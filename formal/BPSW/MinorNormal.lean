import BPSW.MinorPlace
import BPSW.MinorDatum
import BPSW.MinorRecode

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.MinorNormal


open BPSW.MinorVertex BPSW.MinorArray BPSW.MinorCount BPSW.MinorFlat BPSW.TagChoice
open BPSW.MinorFill BPSW.MinorPad BPSW.MinorCell BPSW.BandFamily BPSW.PairTags
open scoped ComplexConjugate
variable {J b N k v y i m U Y L V : ℕ} {I S T A : Finset ℕ} {P : ℕ → Finset ℕ}
  {D B : ℕ → ℝ} {F : Tests I P (m+1)} {r : ℕ → Tags I P}
open BPSW.MinorGraph BPSW.MinorRoot BPSW.MinorLine
variable {g : MinorRoot.Root} {Z n : ℕ}
open BPSW.MinorPlace BPSW.MinorLabel BPSW.MinorAngular BPSW.MinorWord BPSW.MinorPinned

def finish (a : Place I P m) := a.2 = (1,0)

def pairOf (x y : Vertex I P m) : Pair := ((x.2.1,y.2.2),(y.2.1,x.2.2))

def backward (r : ℕ → Tags I P) (g : Root) (a : Arrow I P m) : Edge I P m :=
  (a.1.1,pairOf (decode g (source r a)) (decode g (target r a)),a.1.2.1)

noncomputable def nodes (J b y L V Z U : ℕ) (g : Root)
    (I : Finset ℕ) (P : ℕ → Finset ℕ) (m : ℕ) :=
  (places I P (m+1) U L V Z g).filter fun a => check J b y g.2.1 g.2.2 a.1 a.2

theorem back_forward (hU : 0 < U) (hV : 0 < V) (hg : g ∈ roots U V)
    (hf : Family J b I P) (r : ℕ → Tags I P) (e : Edge I P m) :
    backward r g (forward r g e) = e := by
  unfold backward
  change (e.1,pairOf (decode g (encode g (left r e))) (decode g (encode g (right r e))),e.2.2) = e
  rw [decode_encode hU hV hg hf,decode_encode hU hV hg hf]
  rfl

theorem encode_ok (hU : 0 < U) (hV : 0 < V) (hg : g ∈ roots U V) (J b y : ℕ)
    (x : Vertex I P (MinorTarget.width b+1)) :
    allow (MinorFixed.tests J b y) x ↔ check J b y g.2.1 g.2.2 (encode g x).1 (encode g x).2 :=
  physical hU hV hg J b y x _ (MinorFrame.act_back hU hV hg _)

theorem decode_ok (hU : 0 < U) (hV : 0 < V) (hg : g ∈ roots U V)
    {a : Place I P (MinorTarget.width b+1)}
    (ha : a ∈ nodes J b y L V Z U g I P (MinorTarget.width b)) :
    allow (MinorFixed.tests J b y) (decode g a) := by
  rw [encode_ok hU hV hg,encode_decode hU hV hg (Finset.mem_filter.mp ha).1]
  exact (Finset.mem_filter.mp ha).2

theorem clip_mem (hU : 0 < U) (hV : 0 < V) (hg : g ∈ roots U V)
    {x : Vertex I P m} (hx : x ∈ vertices I P m U L V)
    (hh : (MinorNear.det (g.1,g.2.1) (pos x)).natAbs ≤ Z) :
    point g x ∈ clip (Z+2) := by
  have hs := (Finset.mem_Ioc.mp
    (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_filter.mp hx).1).2).2).2
  have hr := MinorFrameBox.coords hU hV hg (pos x) hs hh
  have h1 : (point g x).1.natAbs ≤ Z+2 := hr.1
  have h2 : (point g x).2.natAbs ≤ Z+2 := hr.2
  exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr (by omega),Finset.mem_Icc.mpr (by omega)⟩

end BPSW.MinorNormal

#check @BPSW.MinorNormal.back_forward
#check @BPSW.MinorNormal.encode_ok
#check @BPSW.MinorNormal.decode_ok
#check @BPSW.MinorNormal.clip_mem
#print axioms BPSW.MinorNormal.back_forward
#print axioms BPSW.MinorNormal.encode_ok
#print axioms BPSW.MinorNormal.decode_ok
#print axioms BPSW.MinorNormal.clip_mem
