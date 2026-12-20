import BPSW.MinorEdgeSplit
import BPSW.MinorMarkTelescoping
import BPSW.MinorGateMean

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.MinorOneCode


open BPSW.MinorCase BPSW.MinorMidpoint BPSW.MinorModel BPSW.MinorTarget
open BPSW.MinorLabel BPSW.MinorNormal BPSW.MinorEnvironment BPSW.MinorOrbit
open BPSW.MinorNetwork BPSW.MinorInitialSupport BPSW.MinorSwapMean
open BPSW.MinorInfluence BPSW.MinorVectorDegree BPSW.MinorFreshSlotsCore

open BPSW.MinorActualDegree BPSW.MinorArrowReverse

open BPSW.MinorEdgeWeights BPSW.MinorGated

open BPSW.MinorEdgeSplit BPSW.MinorProjective BPSW.MinorDifference

noncomputable def patternAt (d : Data) (x : Site d) : Choice d := fun p => code p.val x.2

def primeAt (d : Data) (e : Edge d) (i : ↥d.I) := (d.r e.1.1.1 i).val
def higher (d : Data) (e : Edge d) (i : ↥d.I) :=
  ((Finset.univ : Finset ↥d.I).filter (fun j => i < j)).image (primeAt d e)
def showAt (d : Data) (e : Edge d) (i : ↥d.I) (w : Choice d) :=
  ∀ p : ↥(pool d.I d.P), p.val = primeAt d e i → w p = patternAt d (target d.r e) p

noncomputable def prob (S : Finset ℕ) : ℝ := ∏ p ∈ S, 1/((p:ℝ)+1)

variable {d : Data} {t : Point} {e : Edge d} {x : Site d} {w : Choice d}

theorem slots_sub (d : Data) (x : Site d) : slots x.1 ⊆ pool d.I d.P := by
  rw [← support_singleton x]
  exact MinorAgreement.sub _

theorem code_on (hw : observed x w) (p : ↥(pool d.I d.P)) (hp : p.val ∈ slots x.1) :
    w p = patternAt d x p := by
  obtain ⟨⟨j,i⟩,_,he⟩ := Finset.mem_image.mp hp
  have h : p = index x.1 i j := Subtype.ext he.symm
  rw [h]
  exact hw i j

theorem in_rest (he : e ∈ links d t) (i : ↥d.I) :
    primeAt d e i ∈ rest d (source d.r e) := by
  have hh : primeAt d e i ∈ incoming d e :=
    Finset.mem_image_of_mem (primeAt d e) (Finset.mem_univ i)
  rw [MinorEdgeSplit.diff he] at hh
  exact Finset.mem_sdiff.mpr ⟨slots_sub d _ (Finset.mem_sdiff.mp hh).1,(Finset.mem_sdiff.mp hh).2⟩

theorem after_sub (d : Data) (e : Edge d) (i : ↥d.I) :
    higher d e i ⊆ incoming d e :=
  Finset.image_subset_image (Finset.filter_subset _ _)

theorem excluded (d : Data) (e : Edge d) (i : ↥d.I) : primeAt d e i ∉ higher d e i := by
  intro h
  obtain ⟨j,hj,he⟩ := Finset.mem_image.mp h
  have hi : i.val ≠ j.val := fun he => (Finset.mem_filter.mp hj).2.ne (Subtype.ext he)
  exact Finset.disjoint_left.mp (BandFamily.disjoint d.hf (le_trans (by decide) d.hg)
    i.property j.property hi) (d.r e.1.1.1 i).property
    (show primeAt d e i ∈ d.P j.val by rw [← he]; exact (d.r e.1.1.1 j).property)

theorem stable (d : Data) (e : Edge d) (i : ↥d.I) (w v : Choice d) :
    showAt d e i (splice (higher d e i) w v) ↔ showAt d e i w := by
  refine forall_congr' fun p => forall_congr' fun hp => ?_
  have hh : p.val ∉ higher d e i := hp.symm ▸ excluded d e i
  simp only [splice,if_neg hh]

end BPSW.MinorOneCode

#check @BPSW.MinorOneCode.slots_sub
#check @BPSW.MinorOneCode.code_on
#check @BPSW.MinorOneCode.in_rest
#check @BPSW.MinorOneCode.after_sub
#check @BPSW.MinorOneCode.excluded
#check @BPSW.MinorOneCode.stable
#print axioms BPSW.MinorOneCode.slots_sub
#print axioms BPSW.MinorOneCode.code_on
#print axioms BPSW.MinorOneCode.in_rest
#print axioms BPSW.MinorOneCode.after_sub
#print axioms BPSW.MinorOneCode.excluded
#print axioms BPSW.MinorOneCode.stable
