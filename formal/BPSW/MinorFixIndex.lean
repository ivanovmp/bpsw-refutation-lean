import BPSW.MinorFixedCode
import BPSW.MinorHigherWeight

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.MinorFixIndex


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

def Cost (d : Data) (t : Point) (k : Edge d → ℝ) (R : ℝ) :=
  ∀ x ∈ space d t, ∀ (i : ↥d.I) (p : ℕ) (w : Choice d), (hits d t x i p w).Nonempty →
    (∑ e ∈ hits d t x i p w, k e*prob (higher d e i)) ≤ R

theorem marked {d : Data} {t : Point} {k : Edge d → ℝ} {R : ℝ}
    (hR : 0 ≤ R) (hc : Cost d t k R) : Marked d t k R := by
  rintro ⟨x,p⟩ hx w
  let S := ((marks d t).filter (fun z => key d z = (x,p))).filter fun z => showAt d z.1 z.2 w
  rw [← Finset.sum_filter]
  change (∑ z ∈ S, feeAt d k z) ≤ R
  have hm (z : Mark d) : z ∈ S ↔ z.1 ∈ hits d t x z.2 p w := by
    simp only [S,marks,Finset.mem_filter,Finset.mem_product,Finset.mem_univ,and_true,key,
      Prod.mk.injEq,MinorFixedCode.mem,and_assoc]
  by_cases hs : S.Nonempty
  · obtain ⟨⟨a,i⟩,ha⟩ := hs
    have ha' : a ∈ hits d t x i p w := (hm _).mp ha
    have hi (z) (hz : z ∈ S) : z.2 = i :=
      same_index (((MinorFixedCode.mem.mp ((hm z).mp hz)).2.2.1).trans
        (MinorFixedCode.mem.mp ha').2.2.1.symm)
    have h1 : x ∈ space d t := (Finset.mem_product.mp (Finset.mem_filter.mp hx).1).1
    refine le_trans (le_of_eq ?_) (hc x h1 i p w ⟨_,ha'⟩)
    refine Finset.sum_bij' (fun z _ => z.1) (fun e _ => (e,i)) ?_ ?_ ?_ ?_ ?_
    · intro z hz
      exact hi z hz ▸ (hm z).mp hz
    · exact fun e he => (hm (e,i)).mpr he
    · exact fun z hz => Prod.ext rfl (hi z hz).symm
    · exact fun _ _ => rfl
    · intro z hz
      rw [feeAt,hi z hz]
  rw [Finset.not_nonempty_iff_eq_empty.mp hs,Finset.sum_empty]
  exact hR

end BPSW.MinorFixIndex

#check @BPSW.MinorFixIndex.marked
#print axioms BPSW.MinorFixIndex.marked
