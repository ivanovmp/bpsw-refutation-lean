import BPSW.GramOwn
import BPSW.GramCoprime

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.GramJoin


open MinorCase MinorMidpoint MinorTarget MinorArray MinorEnvironment
open MinorLine (Vec det)
open GramTagLift (Index)
open PairTags (tags)
open MinorEdgeSpacing (prim)
variable {d : Data} {t : Point}

open GramEnds MinorActualDegree MinorNetwork
open MinorFreshSlotsCore (fresh)
open MinorSwapMean (ave splice)
open MinorOneCode (slots_sub code_on)
open MinorOrbit (sqNorm)
variable {r : Draw d} {x y : Index} {w : Choice d} {f : Family d}

open MinorEdgeWeights (links)
open MinorEdgeSplit (own clean)
open MinorArrowReverse (rev)
open GramBasis (num)
open GramOwn (value)
open scoped ComplexConjugate
variable {e : Edge d} {g : Family d}

def src (e : Edge d) : Index := (e.2.1,e.1.1.2)
def dst (e : Edge d) : Index := (e.2.2,e.1.1.1)
def OK (r : Draw d) (x y : Index) :=
  y.2.Coprime x.2 ∧ (total r.2:ℤ) ∣ det x.1 y.1 ∧
    |num (total r.2) x.1 y.1| ≤ (↑(2^d.y:ℕ):ℤ)
def arrow (r : Draw d) (x y : Index) : Edge d :=
  (((y.2,x.2),r,num (total r.2) x.1 y.1),x.1,y.1)
noncomputable def group (d : Data) (t : Point) (r : Draw d) :=
  (links d t).filter fun e => e.1.2.1 = r

theorem allowed (he : e ∈ links d t) : Allowed d e.1.2.1 := by
  have h := (Finset.mem_filter.mp (MinorEdgeWeights.mem.mp he).1).2
  exact ⟨h.1,h.2.1.1⟩

theorem data (he : e ∈ links d t) :
    src e ∈ ends d t e.1.2.1 ∧ dst e ∈ ends d t e.1.2.1 ∧
    OK e.1.2.1 (src e) (dst e) ∧ arrow e.1.2.1 (src e) (dst e) = e := by
  obtain ⟨ha,hs,ht⟩ := MinorEdgeWeights.mem.mp he
  obtain ⟨hmem,_,hacc,hd⟩ := Finset.mem_filter.mp ha
  obtain ⟨hpair,hclip⟩ := Finset.mem_product.mp hmem
  obtain ⟨hgood,hw⟩ := Finset.mem_product.mp hpair
  obtain ⟨htags,hcop⟩ := Finset.mem_filter.mp hgood
  obtain ⟨hy,hx⟩ := Finset.mem_product.mp htags
  obtain ⟨hc,hc'⟩ := Finset.mem_product.mp hclip
  have hn : num (total e.1.2.1.2) e.2.1 e.2.2 = e.1.2.2 := by
    have hp := (MinorPieces.size d.hf e.1.2.1.2).1
    rw [num,hd,Int.mul_ediv_cancel_left _ (by positivity : (total e.1.2.1.2:ℤ) ≠ 0)]
  refine ⟨GramEnds.mem.mpr ⟨⟨hc,hx⟩,hs,hacc.2.2⟩,
    GramEnds.mem.mpr ⟨⟨hc',hy⟩,ht,hacc.2.1⟩,⟨hcop,⟨_,hd⟩,?_⟩,?_⟩
  · change |num (total e.1.2.1.2) e.2.1 e.2.2| ≤ _
    rw [hn]
    exact abs_le.mpr (Finset.mem_Icc.mp (Finset.mem_product.mp hw).2)
  · simp only [arrow,src,dst,hn]

theorem back (hr : Allowed d r) (hx : x ∈ ends d t r) (hy : y ∈ ends d t r)
    (h : OK r x y) : arrow r x y ∈ group d t r := by
  obtain ⟨⟨hc,ht⟩,hs,ha⟩ := GramEnds.mem.mp hx
  obtain ⟨⟨hc',ht'⟩,hs',ha'⟩ := GramEnds.mem.mp hy
  refine Finset.mem_filter.mpr ⟨MinorEdgeWeights.mem.mpr ⟨?_,hs,hs'⟩,rfl⟩
  refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨?_,?_⟩,
    Finset.mem_product.mpr ⟨hc,hc'⟩⟩,hr.1,⟨hr.2,ha',ha⟩,(GramBasis.mul_num h.2.1).symm⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ht',ht⟩,h.1⟩
  · exact Finset.mem_product.mpr ⟨Finset.mem_univ _,Finset.mem_Icc.mpr (abs_le.mp h.2.2)⟩

noncomputable def pairs (d : Data) (t : Point) (r : Draw d) :=
  (ends d t r ×ˢ ends d t r).filter fun z => OK r z.1 z.2

theorem into (he : e ∈ group d t r) :
    (src e,dst e) ∈ pairs d t r ∧ arrow r (src e) (dst e) = e := by
  obtain ⟨h,rfl⟩ := Finset.mem_filter.mp he
  obtain ⟨hx,hy,hp,hb⟩ := data h
  exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx,hy⟩,hp⟩,hb⟩

theorem bij (hr : Allowed d r) (F : Edge d → ℂ) :
    ∑ e ∈ group d t r, F e = ∑ z ∈ pairs d t r, F (arrow r z.1 z.2) := by
  refine Finset.sum_bij' (fun e _ => (src e,dst e)) (fun z _ => arrow r z.1 z.2)
    (fun _ he => (into he).1) ?_ (fun _ he => (into he).2) (fun _ _ => rfl) ?_
  · intro z hz
    obtain ⟨hm,hp⟩ := Finset.mem_filter.mp hz
    exact back hr (Finset.mem_product.mp hm).1 (Finset.mem_product.mp hm).2 hp
  · exact fun _ he => congrArg F (into he).2.symm

end BPSW.GramJoin

#check @BPSW.GramJoin.allowed
#check @BPSW.GramJoin.data
#check @BPSW.GramJoin.back
#check @BPSW.GramJoin.into
#check @BPSW.GramJoin.bij
#print axioms BPSW.GramJoin.allowed
#print axioms BPSW.GramJoin.data
#print axioms BPSW.GramJoin.back
#print axioms BPSW.GramJoin.into
#print axioms BPSW.GramJoin.bij
