import BPSW.MinorExactCount
import BPSW.MinorMarkedGrid
import BPSW.MinorProbeDifference

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.MinorExactPair


open BPSW.MinorCase BPSW.MinorMidpoint BPSW.MinorModel BPSW.MinorTarget
open BPSW.MinorLabel BPSW.MinorNormal BPSW.MinorEnvironment BPSW.MinorOrbit
open BPSW.MinorNetwork BPSW.MinorInitialSupport BPSW.MinorSwapMean
open BPSW.MinorInfluence BPSW.MinorVectorDegree BPSW.MinorFreshSlotsCore

open BPSW.MinorActualDegree BPSW.MinorArrowReverse

open BPSW.MinorEdgeWeights BPSW.MinorGated

open BPSW.MinorEdgeSplit BPSW.MinorProjective BPSW.MinorDifference

open BPSW.MinorOneCode BPSW.MinorPairPrice

open BPSW.MinorPositive BPSW.MinorLine BPSW.MinorFrame
open BPSW.MinorDirection BPSW.MinorUniqueEdge

open BPSW.MinorEdgeSpacing

open BPSW.MinorFixedCode

open BPSW.MinorHigherMarginal
open BPSW.MinorArray (Arr Pick)
open BPSW.PairTags (tags)
open BPSW.MinorTrial (lowerSet)
open BPSW.MinorFixIndex
variable {d : Data} {t : Point} {x : Site d} {i : ↥d.I} {p : ℕ} {w : Choice d}

open BPSW.MinorMarkedProbe (probe mem_trial)
open BPSW.MinorExactCount (exactHits)
open BPSW.MinorRoughFill (fill)
open BPSW.MinorMenu (high)
open BPSW.MinorMarkedGrid (s k)

def filterAt (d : Data) (t : Point) (x : Site d) : MinorFilter.Probe :=
  fun j B => MinorLine.Bad x.2 (s d) (k t) j 1 B

private theorem formula {X : Arr d.I d.P 1} {e : Edge d}
    (he : e ∈ fill (exactHits d t x i p w) i X) :
    det x.2 e.2.2 = (MinorArray.total x.1:ℤ)-p*((high i (X 0):ℤ)*probe d e i) := by
  obtain ⟨hl,hx,hp,hh,ht⟩ := MinorExactCount.mem he
  have hz : e.2.1 = x.2 := congrArg Prod.snd hx
  have h := MinorMarkedProbe.det_eq hl i ht
  rw [hz,hx,hp,MinorTagSplit.high_eq i _ (X 0) hh,mul_assoc] at h
  exact h

theorem test (ht : t ∈ grid (res d)) (hx : x ∈ space d t) (X : Arr d.I d.P 1)
    (e : Edge d) (he : e ∈ fill (exactHits d t x i p w) i X)
    (e' : Edge d) (he' : e' ∈ fill (exactHits d t x i p w) i X)
    (hlt : probe d e i < probe d e' i) :
    filterAt d t x ((probe d e' i - probe d e i) * high i (X 0)) (2^BandGrid.lo 8000 d.b i.val) := by
  obtain ⟨hl,hxe,hp,hs⟩ := MinorFixedCode.mem.mp
    (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).1
  obtain ⟨hl',hxe',hp',hs'⟩ := MinorFixedCode.mem.mp
    (Finset.mem_filter.mp (Finset.mem_filter.mp he').1).1
  have hpr := (new_prime hl hp).1
  have hv := (MinorEdgeWeights.mem.mp hl).2.2
  have hw := (MinorEdgeWeights.mem.mp hl').2.2
  have hd := (MinorProjective.eq_iff hpr (prim hv) (prim hw)).mp (code_eq hl hp hs hp' hs')
  have hf := no_dvd hl hp
  rw [hxe] at hf
  have hB : 2^BandGrid.lo 8000 d.b i.val ≤ p := by
    rw [← hp]
    exact (Finset.mem_Ioc.mp (Finset.mem_filter.mp
      (d.hf.band _ i.property (d.r e.1.1.1 i).property)).1).1.le
  have hb := mem_trial e i
  have hb' := mem_trial e' i
  rw [hxe] at hb
  rw [hxe'] at hb'
  have hj := (MinorAngleTest.legal d x).snd i X (probe d e i,probe d e' i)
    (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hb,hb'⟩,hlt⟩)
  obtain ⟨u,c,hu⟩ := MinorMarkedGrid.completion d t
  refine MinorProbeDifference.witness hu hj.1
    (lt_of_le_of_lt (Int.ofNat_le.mpr hj.2) (MinorMarkedGrid.lower ht hx)) hB hpr hf hd
      (formula he) (formula he') ?_ (MinorMarkedGrid.small hx hv hw)
  rw [Nat.cast_mul,Nat.cast_sub hlt.le]
  ring

end BPSW.MinorExactPair

#check @BPSW.MinorExactPair.test
#print axioms BPSW.MinorExactPair.test
