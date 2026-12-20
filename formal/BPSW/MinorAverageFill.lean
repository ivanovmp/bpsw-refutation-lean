import BPSW.MinorRoughFill

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.MinorAverageFill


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

open BPSW.MinorRoughFill

theorem average {c R : ℝ} (hc : 0 ≤ c) (E : Finset (Edge d)) (hE : E ⊆ links d t)
    (i : ↥d.I) (h : ∀ X : Arr d.I d.P 1, c*(1/(↑(width d.b+1:ℕ):ℝ)^8000)*
      ((fill E i X).card:ℝ) ≤ R) :
    (∑ e ∈ E, MinorGraph.rate d.i e.1.2.1*c*prob (higher d e i)) ≤ R := by
  let r := c*(1/(↑(width d.b+1:ℕ):ℝ)^8000)
  let g (e : Edge d) (X : Arr d.I d.P 1) :=
    if matchAbove i (d.r e.1.1.1) X then MinorProb.prob X else 0
  have hpoint (e) (he : e ∈ E) :
      MinorGraph.rate d.i e.1.2.1*c*prob (higher d e i) ≤
      ∑ X : Arr d.I d.P 1, r*g e X := by
    rw [← Finset.mul_sum]
    unfold r g
    rw [← marginal d.hf i (d.r e.1.1.1),mul_comm _ c,mul_assoc c,mul_assoc c]
    exact mul_le_mul_of_nonneg_left (MinorHigherWeight.bound (hE he) i) hc
  refine (Finset.sum_le_sum hpoint).trans ?_
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ X : Arr d.I d.P 1, R*MinorProb.prob X := by
      refine Finset.sum_le_sum fun X _ => ?_
      have hn : 0 ≤ MinorProb.prob X := by
        have hh := zero_lt_one.trans_le (MinorVertex.one_le d.hf)
        unfold MinorProb.prob
        positivity
      have heq : (∑ e ∈ E, g e X) = ((fill E i X).card:ℝ)*MinorProb.prob X := by
        change (∑ e ∈ E, if matchAbove i (d.r e.1.1.1) X then MinorProb.prob X else 0) = _
        rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
        rfl
      rw [← Finset.mul_sum,heq,← mul_assoc]
      exact mul_le_mul_of_nonneg_right (h X) hn
    _ = _ := by rw [← Finset.mul_sum,MinorProb.mass d.hf 1,mul_one]

theorem rough_bound (d : Data) (t : Point) :
    Marked d t (rough d) (210/(d.b:ℝ)^258) := by
  refine marked (by positivity) ?_
  intro x _ i p w h
  exact average (c:=5*(d.b:ℝ)^192/↑(2^d.y:ℕ)) (t:=t) (by positivity)
    (hits d t x i p w) (fun _ he => (MinorFixedCode.mem.mp he).1) i
    (MinorRoughFill.bound h)

end BPSW.MinorAverageFill

#check @BPSW.MinorAverageFill.average
#check @BPSW.MinorAverageFill.rough_bound
#print axioms BPSW.MinorAverageFill.average
#print axioms BPSW.MinorAverageFill.rough_bound
