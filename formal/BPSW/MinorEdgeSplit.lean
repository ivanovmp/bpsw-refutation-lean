import BPSW.MinorEdgeWeights
import BPSW.MinorGated

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.MinorEdgeSplit


open BPSW.MinorCase BPSW.MinorMidpoint BPSW.MinorModel BPSW.MinorTarget
open BPSW.MinorLabel BPSW.MinorNormal BPSW.MinorEnvironment BPSW.MinorOrbit
open BPSW.MinorNetwork BPSW.MinorInitialSupport BPSW.MinorSwapMean
open BPSW.MinorInfluence BPSW.MinorVectorDegree BPSW.MinorFreshSlotsCore

open BPSW.MinorActualDegree BPSW.MinorArrowReverse

open BPSW.MinorEdgeWeights BPSW.MinorGated

noncomputable def incoming (d : Data) (e : Edge d) := fresh (d.r e.1.1.1)
noncomputable def firstPart (d : Data) (f : Family d) (e : Edge d) :=
  part (observed (source d.r e)) (observed (target d.r e))
    (incoming d e) (f (source d.r e))
noncomputable def restPart (d : Data) (f : Family d) (e : Edge d) :=
  tail (observed (source d.r e)) (observed (target d.r e))
    (incoming d e) (f (source d.r e))
noncomputable def own (d : Data) (f : Family d) (e : Edge d) :=
  ave (incoming d (rev e)) (f (source d.r e))
noncomputable def clean (d : Data) (t : Point) (f g : Family d) : ℂ :=
  ∑ e ∈ links d t, (graph d t).k e * pair (own d f e) (own d g (rev e))
noncomputable def marked (d : Data) (t : Point) (f g : Family d) : ℂ :=
  MinorSix.rem (links d t) (graph d t).k (firstPart d f) (restPart d f)
    (firstPart d g ∘ rev) (restPart d g ∘ rev)

variable {d : Data} {t : Point} {e : Edge d} {f g : Family d}

theorem diff (he : e ∈ links d t) : incoming d e =
    slots (target d.r e).1 \ slots (source d.r e).1 :=
  (MinorFreshSlots.differences d.hf (le_trans (by decide) d.hg) d.sec (mem.mp he).1).1.symm

theorem preserve (he : e ∈ links d t) (w v : Choice d) :
    observed (source d.r e) (splice (incoming d e) w v) ↔ observed (source d.r e) w := by
  refine forall_congr' fun i => forall_congr' fun j => ?_
  have hp : (index (source d.r e).1 i j).val ∉ incoming d e := by
    rw [diff he]
    exact fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_image.mpr
      ⟨(j,i),Finset.mem_univ _,rfl⟩)
  simp only [splice,if_neg hp]

theorem identity (hf : Good d t f) (hg : Good d t g) :
    bilinear (graph d t) f g = clean d t f g + marked d t f g := by
  unfold bilinear clean marked MinorSix.rem
  change (∑ e ∈ links d t, (graph d t).k e * pair (f (source d.r e)) (g (target d.r e))) = _
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e he => ?_
  obtain ⟨_,hs,ht⟩ := mem.mp he
  rw [← mul_add]
  apply congrArg ((graph d t).k e * ·)
  simp only [Function.comp_apply,own,rev_rev]
  exact MinorGated.split _ _ _ _ _ _ (hf.1 _ hs) (hg.1 _ ht)
    (preserve he) (preserve (reverse.mpr he))

end BPSW.MinorEdgeSplit

#check @BPSW.MinorEdgeSplit.diff
#check @BPSW.MinorEdgeSplit.preserve
#check @BPSW.MinorEdgeSplit.identity
#print axioms BPSW.MinorEdgeSplit.diff
#print axioms BPSW.MinorEdgeSplit.preserve
#print axioms BPSW.MinorEdgeSplit.identity
