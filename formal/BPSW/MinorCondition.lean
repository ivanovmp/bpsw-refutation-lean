import BPSW.MinorOneCode

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.MinorCondition


open BPSW.MinorCase BPSW.MinorMidpoint BPSW.MinorModel BPSW.MinorTarget
open BPSW.MinorLabel BPSW.MinorNormal BPSW.MinorEnvironment BPSW.MinorOrbit
open BPSW.MinorNetwork BPSW.MinorInitialSupport BPSW.MinorSwapMean
open BPSW.MinorInfluence BPSW.MinorVectorDegree BPSW.MinorFreshSlotsCore

open BPSW.MinorActualDegree BPSW.MinorArrowReverse

open BPSW.MinorEdgeWeights BPSW.MinorGated

open BPSW.MinorEdgeSplit BPSW.MinorProjective BPSW.MinorDifference

open BPSW.MinorOneCode BPSW.MinorPairPrice

variable {d : Data} {t : Point} {e : Edge d}

theorem sub_in (he : e ∈ links d t) : incoming d e ⊆ pool d.I d.P := by
  rw [MinorEdgeSplit.diff he]
  exact Finset.Subset.trans Finset.sdiff_subset (slots_sub d _)

theorem code_in (he : e ∈ links d t) {w : Choice d} (hw : observed (target d.r e) w)
    (p : ↥(pool d.I d.P)) (hp : p.val ∈ incoming d e) :
    w p = patternAt d (target d.r e) p := by
  rw [MinorEdgeSplit.diff he] at hp
  exact code_on (d:=d) hw p (Finset.mem_sdiff.mp hp).1

def activePair (d : Data) (e : Edge d) (w : Choice d) :=
  observed (source d.r e) w ∧ observed (target d.r e) w

theorem first (he : e ∈ links d t) (f : Family d) :
    sqNorm (firstPart d f e) ≤ prob (incoming d e)*sqNorm (f (source d.r e)) := by
  have h := MinorGateMean.bound (sub_in he) (patternAt d (target d.r e))
    (f (source d.r e)) (activePair d e) (fun _ => True)
    (fun _ hw => ⟨code_in he hw.2,trivial⟩) (fun _ _ => Iff.rfl)
  simp only [if_true] at h
  have eq : firstPart d f e = fun w => if activePair d e w then
      ave (incoming d e) (f (source d.r e)) w else 0 := by
    funext w
    by_cases ha : observed (source d.r e) w ∧ observed (target d.r e) w <;>
      simp only [firstPart,part,activePair,ha,if_false]
  rw [eq]
  exact h

theorem single (he : e ∈ links d t) (i : ↥d.I) (f : Choice d → ℂ) :
    sqNorm (fun w => if activePair d e w then ave (higher d e i) f w else 0) ≤
      prob (higher d e i)*sqNorm (fun w => if showAt d e i w then f w else 0) := by
  have hs := after_sub d e i
  refine MinorGateMean.bound (hs.trans (sub_in he)) (patternAt d (target d.r e))
    f _ _ ?_ (MinorOneCode.stable d e i)
  intro w hw
  refine ⟨fun p hp => code_in he hw.2 p (hs hp),fun p hp => code_in he hw.2 p ?_⟩
  rw [hp]
  exact Finset.mem_image_of_mem (primeAt d e) (Finset.mem_univ i)

theorem tail_bound (he : e ∈ links d t) (f : Family d) :
    sqNorm (restPart d f e) ≤ (8000:ℝ)*∑ i : ↥d.I,
      prob (higher d e i)*sqNorm (fun w => if showAt d e i w then
        Q (primeAt d e i) (f (source d.r e)) w else 0) := by
  have h := MinorMarkTelescoping.bound d.I (primeAt d e) (f (source d.r e)) (activePair d e)
  rw [d.hf.card,Nat.cast_ofNat] at h
  have eq : restPart d f e = fun w => if activePair d e w then
      (f (source d.r e) - ave (incoming d e) (f (source d.r e))) w else 0 := by
    funext w
    by_cases ha : observed (source d.r e) w ∧ observed (target d.r e) w <;>
      simp only [restPart,tail,activePair,ha,if_false]
  rw [eq]
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact Finset.sum_le_sum fun i _ => single he i _

end BPSW.MinorCondition

#check @BPSW.MinorCondition.sub_in
#check @BPSW.MinorCondition.code_in
#check @BPSW.MinorCondition.first
#check @BPSW.MinorCondition.single
#check @BPSW.MinorCondition.tail_bound
#print axioms BPSW.MinorCondition.sub_in
#print axioms BPSW.MinorCondition.code_in
#print axioms BPSW.MinorCondition.first
#print axioms BPSW.MinorCondition.single
#print axioms BPSW.MinorCondition.tail_bound
