import BPSW.MinorUniqueEdge
import BPSW.MinorOneCode

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.MinorPlainInjection


open BPSW.MinorCase BPSW.MinorMidpoint BPSW.MinorModel BPSW.MinorTarget
open BPSW.MinorLabel BPSW.MinorNormal BPSW.MinorEnvironment BPSW.MinorOrbit
open BPSW.MinorNetwork BPSW.MinorInitialSupport BPSW.MinorSwapMean
open BPSW.MinorInfluence BPSW.MinorVectorDegree BPSW.MinorFreshSlotsCore

open BPSW.MinorActualDegree BPSW.MinorArrowReverse

open BPSW.MinorEdgeWeights BPSW.MinorGated

open BPSW.MinorEdgeSplit BPSW.MinorProjective BPSW.MinorDifference

open BPSW.MinorOneCode BPSW.MinorPairPrice

open BPSW.MinorArray

abbrev DrawTag (d : Data) := Pick d.I (width d.b+1) × Arr d.I d.P 1

noncomputable def chance (d : Data) (x : DrawTag d) :=
  (1/(↑(width d.b+1:ℕ):ℝ)^8000)*MinorProb.prob x.2
def record (d : Data) (e : Edge d) : DrawTag d := (e.1.2.1.1, fun _ => d.r e.1.1.1)

theorem total (d : Data) : (∑ x : DrawTag d, chance d x) = 1 := by
  simp only [chance,Fintype.sum_prod_type,← Finset.mul_sum,MinorProb.mass d.hf,
    mul_one,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Pick,
    Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,d.hf.card,Nat.cast_pow]
  exact div_mul_cancel₀ _ (pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)))

theorem nonneg (d : Data) (x : DrawTag d) : 0 ≤ chance d x := by
  have hh := zero_lt_one.trans_le (MinorVertex.one_le d.hf)
  unfold chance
  refine mul_nonneg (div_nonneg zero_le_one (pow_nonneg (Nat.cast_nonneg _) _)) ?_
  unfold MinorProb.prob
  positivity

variable {d : Data} {t : Point} {e e' : Edge d}

theorem same (he : e ∈ links d t) (he' : e' ∈ links d t)
    (hr : record d e = record d e') : e.1.1.1 = e'.1.1.1 := by
  have ha (z) (hz : z ∈ links d t) : TagChoice.product (d.r z.1.1.1) = z.1.1.1 := by
    have hg := (Finset.mem_product.mp
      (Finset.mem_product.mp (Finset.mem_filter.mp (mem.mp hz).1).1).1).1
    exact d.sec _ (Finset.mem_product.mp (Finset.mem_filter.mp hg).1).1
  rw [← ha _ he,← ha _ he']
  exact congrArg TagChoice.product (congrFun (congrArg Prod.snd hr) 0)

theorem injective (he : e ∈ links d t) (he' : e' ∈ links d t)
    (h : source d.r e = source d.r e') (hr : record d e = record d e')
    (ht : e.1.2.2 = e'.1.2.2) : e = e' := by
  exact MinorUniqueEdge.unique he he' h (congrArg (fun z : DrawTag d => z.1) hr) (same he he' hr) ht

theorem sharp_injective (he : e ∈ links d t) (he' : e' ∈ links d t)
    (h : source d.r e = source d.r e') (hr : record d e = record d e')
    (hz : e.1.2.2 = (e.1.1.2:ℤ)-e.1.1.1) (hz' : e'.1.2.2 = (e'.1.1.2:ℤ)-e'.1.1.1) :
    e = e' := by
  have hc := (MinorUniqueEdge.recover he he' h (congrArg (fun z : DrawTag d => z.1) hr)).2
  exact injective he he' h hr (by rw [hz,hz',hc,same he he' hr])

end BPSW.MinorPlainInjection

#check @BPSW.MinorPlainInjection.total
#check @BPSW.MinorPlainInjection.nonneg
#check @BPSW.MinorPlainInjection.injective
#check @BPSW.MinorPlainInjection.same
#check @BPSW.MinorPlainInjection.sharp_injective
#print axioms BPSW.MinorPlainInjection.total
#print axioms BPSW.MinorPlainInjection.nonneg
#print axioms BPSW.MinorPlainInjection.injective
#print axioms BPSW.MinorPlainInjection.same
#print axioms BPSW.MinorPlainInjection.sharp_injective
