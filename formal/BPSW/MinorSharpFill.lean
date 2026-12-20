import BPSW.MinorExactPair

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.MinorSharpFill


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

open BPSW.MinorExactPair (filterAt)

theorem average (E : Finset (Edge d)) (hE : E ⊆ links d t) (i : ↥d.I) :
    (∑ e ∈ E, MinorGraph.rate d.i e.1.2.1*prob (higher d e i)) ≤
    (1/(↑(width d.b+1:ℕ):ℝ)^8000)*∑ X : Arr d.I d.P 1,
      MinorProb.prob X*((fill E i X).card:ℝ) := by
  let r := 1/(↑(width d.b+1:ℕ):ℝ)^8000
  let g (e : Edge d) (X : Arr d.I d.P 1) :=
    if matchAbove i (d.r e.1.1.1) X then MinorProb.prob X else 0
  have hpoint (e) (he : e ∈ E) :
      MinorGraph.rate d.i e.1.2.1*prob (higher d e i) ≤
      r*∑ X : Arr d.I d.P 1, g e X := by
    unfold g
    rw [← marginal d.hf i (d.r e.1.1.1)]
    exact MinorHigherWeight.bound (hE he) i
  refine (Finset.sum_le_sum hpoint).trans_eq ?_
  rw [← Finset.mul_sum, Finset.sum_comm]
  apply congrArg (r * ·)
  refine Finset.sum_congr rfl fun X _ => ?_
  unfold g
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_comm]
  rfl

theorem mass (ht : t ∈ grid (res d)) (hx : x ∈ space d t)
    (i : ↥d.I) (p : ℕ) (w : Choice d) :
    (∑ X : Arr d.I d.P 1, MinorProb.prob X*
      ((fill (exactHits d t x i p w) i X).card:ℝ)) ≤ 2 := by
  let A := MinorMenu.data 8000 d.b d.y x.1
  let f := filterAt d t x
  let g (X : Arr d.I d.P 1) := ∑ a ∈ A.pairs i,
    if f (MinorFilter.shift A i X a) (A.scale i) then (1:ℝ) else 0
  have hpass : pass d t x := (Finset.mem_filter.mp hx).2
  have hu : MinorFilter.OK A f := hpass.2
  calc
    _ ≤ ∑ X : Arr d.I d.P 1, MinorProb.prob X * (1+g X) := by
      refine Finset.sum_le_sum fun X _ => mul_le_mul_of_nonneg_left ?_ ?_
      · exact MinorExactCount.count X f (MinorExactPair.test ht hx X)
      · have hh := zero_lt_one.trans_le (MinorVertex.one_le d.hf)
        unfold MinorProb.prob
        positivity
    _ = 1 + MinorFilter.omegaSum A i f := by
      simp only [mul_add,mul_one,Finset.sum_add_distrib,MinorProb.mass d.hf 1]
      rfl
    _ ≤ 2 := by linarith only [hu.2 i]

theorem sharp_bound (ht : t ∈ grid (res d)) :
    Marked d t (sharp d) (2/(↑(width d.b+1:ℕ):ℝ)^8000) := by
  have hr : 0 ≤ (1/(↑(width d.b+1:ℕ):ℝ)^8000) :=
    div_nonneg zero_le_one (pow_nonneg (Nat.cast_nonneg _) _)
  refine marked (div_nonneg (by norm_num) (pow_nonneg (Nat.cast_nonneg _) _)) ?_
  intro x hx i p w _
  have heq : (∑ e ∈ hits d t x i p w, sharp d e * prob (higher d e i)) =
      ∑ e ∈ exactHits d t x i p w, MinorGraph.rate d.i e.1.2.1 * prob (higher d e i) := by
    unfold exactHits
    conv_rhs => rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun e _ => by
      unfold sharp
      by_cases h : e.1.2.2 = (e.1.1.2:ℤ)-e.1.1.1 <;> simp [h]
  rw [heq]
  refine (average (t:=t) _ (fun _ he =>
    (MinorFixedCode.mem.mp (Finset.mem_filter.mp he).1).1) i).trans ?_
  refine (mul_le_mul_of_nonneg_left (mass ht hx i p w) hr).trans_eq ?_
  rw [div_mul_eq_mul_div,one_mul]

end BPSW.MinorSharpFill

#check @BPSW.MinorSharpFill.average
#check @BPSW.MinorSharpFill.mass
#check @BPSW.MinorSharpFill.sharp_bound
#print axioms BPSW.MinorSharpFill.average
#print axioms BPSW.MinorSharpFill.mass
#print axioms BPSW.MinorSharpFill.sharp_bound
