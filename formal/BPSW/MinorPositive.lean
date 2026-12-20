import BPSW.MinorCondition
import BPSW.MinorFibers

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.MinorPositive


open BPSW.MinorCase BPSW.MinorMidpoint BPSW.MinorModel BPSW.MinorTarget
open BPSW.MinorLabel BPSW.MinorNormal BPSW.MinorEnvironment BPSW.MinorOrbit
open BPSW.MinorNetwork BPSW.MinorInitialSupport BPSW.MinorSwapMean
open BPSW.MinorInfluence BPSW.MinorVectorDegree BPSW.MinorFreshSlotsCore

open BPSW.MinorActualDegree BPSW.MinorArrowReverse

open BPSW.MinorEdgeWeights BPSW.MinorGated

open BPSW.MinorEdgeSplit BPSW.MinorProjective BPSW.MinorDifference

open BPSW.MinorOneCode BPSW.MinorPairPrice

variable {d : Data} {t : Point} {k : Edge d → ℝ} {C R : ℝ}

def Plain (d : Data) (t : Point) (k : Edge d → ℝ) (C : ℝ) :=
  ∀ x ∈ space d t, (∑ e ∈ (links d t).filter (fun e => source d.r e = x),
    k e * prob (incoming d e)) ≤ C

abbrev Key (d : Data) := Site d × ℕ
abbrev Mark (d : Data) := Edge d × ↥d.I

noncomputable def keys (d : Data) (t : Point) : Finset (Key d) :=
  (space d t ×ˢ pool d.I d.P).filter fun z => z.2 ∈ rest d z.1
noncomputable def marks (d : Data) (t : Point) : Finset (Mark d) :=
  links d t ×ˢ Finset.univ
def key (d : Data) (z : Mark d) : Key d := (source d.r z.1, primeAt d z.1 z.2)
noncomputable def feeAt (d : Data) (k : Edge d → ℝ) (z : Mark d) :=
  k z.1 * prob (higher d z.1 z.2)
def Marked (d : Data) (t : Point) (k : Edge d → ℝ) (R : ℝ) :=
  ∀ y ∈ keys d t, ∀ w : Choice d, (∑ z ∈ (marks d t).filter (fun z => key d z = y),
    if showAt d z.1 z.2 w then feeAt d k z else 0) ≤ R

theorem key_mem (z : Mark d) (hz : z ∈ marks d t) : key d z ∈ keys d t := by
  have he := (Finset.mem_product.mp hz).1
  have hp := in_rest he z.2
  exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨(mem.mp he).2.1,
    (Finset.mem_sdiff.mp hp).1⟩,hp⟩

theorem first_weight (hk : ∀ e ∈ links d t, 0 ≤ k e) (hc : Plain d t k C) (f : Family d) :
    weight (links d t) k (firstPart d f) ≤ C * MinorOrbit.size (graph d t) f := by
  have h := MinorFibers.weighted (p:=source d.r) (A:=links d t) (X:=space d t)
    (c:=fun e => k e * prob (incoming d e)) (fun _ he => (mem.mp he).2.1)
    (C:=C) (fun x hx => by
      refine le_trans (le_of_eq ?_) (hc x hx)
      exact Finset.sum_congr (by ext a; simp only [Finset.mem_filter]) fun _ _ => rfl)
    (fun x => sqNorm (f x)) (fun _ _ => squared _)
  refine le_trans (Finset.sum_le_sum fun e he => ?_) h
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (MinorCondition.first he f) (hk e he)

private theorem sum_keys (d : Data) (t : Point) (f : Family d) :
    (∑ y ∈ keys d t, sqNorm (Q y.2 (f y.1))) =
      ∑ x ∈ space d t, MinorInfluence.cost (rest d x) (f x) := by
  rw [keys,Finset.sum_filter,Finset.sum_product]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hs : (pool d.I d.P).filter (fun p => p ∈ rest d x) = rest d x := by
    ext p
    simp only [rest,Finset.mem_filter,Finset.mem_sdiff]
    tauto
  rw [← Finset.sum_filter,hs]
  rfl

theorem tail_weight (hk : ∀ e ∈ links d t, 0 ≤ k e) (hr : Marked d t k R)
    (hR : 0 ≤ R) {f : Family d} (hf : Good d t f) :
    weight (links d t) k (restPart d f) ≤ 8000*R*((8000*(d.b:ℝ))*MinorOrbit.size (graph d t) f) := by
  have h := MinorFibers.gated (p:=key d) (A:=marks d t) (X:=keys d t)
    (c:=feeAt d k) key_mem (fun z w => showAt d z.1 z.2 w) (C:=R) (fun x hx w => by
      refine le_trans (le_of_eq ?_) (hr x hx w)
      exact Finset.sum_congr (by ext a; simp only [Finset.mem_filter]) fun _ _ => rfl)
    (fun y => Q y.2 (f y.1))
  rw [sum_keys,marks,Finset.sum_product] at h
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left h (show (0:ℝ) ≤ 8000 by positivity)).trans ?_)
  · rw [MinorPairPrice.weight,Finset.mul_sum]
    refine Finset.sum_le_sum fun e he => ?_
    refine (mul_le_mul_of_nonneg_left (MinorCondition.tail_bound he f) (hk e he)).trans_eq ?_
    rw [mul_left_comm,Finset.mul_sum _ _ (k e)]
    simp only [key,feeAt,mul_assoc]
  · rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_left hf.2 (by positivity)

end BPSW.MinorPositive

#check @BPSW.MinorPositive.key_mem
#check @BPSW.MinorPositive.first_weight
#check @BPSW.MinorPositive.tail_weight
#print axioms BPSW.MinorPositive.key_mem
#print axioms BPSW.MinorPositive.first_weight
#print axioms BPSW.MinorPositive.tail_weight
