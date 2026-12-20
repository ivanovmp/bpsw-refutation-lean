import BPSW.MinorActualDegree
import BPSW.MinorArrowReverse

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.MinorEdgeWeights


open BPSW.MinorCase BPSW.MinorMidpoint BPSW.MinorModel BPSW.MinorTarget
open BPSW.MinorLabel BPSW.MinorNormal BPSW.MinorEnvironment BPSW.MinorOrbit
open BPSW.MinorNetwork BPSW.MinorInitialSupport BPSW.MinorSwapMean
open BPSW.MinorInfluence BPSW.MinorVectorDegree BPSW.MinorFreshSlotsCore

open BPSW.MinorActualDegree BPSW.MinorArrowReverse

noncomputable def links (d : Data) (t : Point) := MinorOrbit.arrows (graph d t)

noncomputable def sharp (d : Data) (e : Edge d) : ℝ :=
  MinorGraph.rate d.i e.1.2.1 * (if e.1.2.2 = (e.1.1.2:ℤ)-e.1.1.1 then 1 else 0)
noncomputable def rough (d : Data) (e : Edge d) : ℝ :=
  MinorGraph.rate d.i e.1.2.1 * (5*(d.b:ℝ)^192/↑(2^d.y:ℕ))

variable {d : Data} {t : Point} {e : Edge d}

theorem mem : e ∈ links d t ↔ e ∈ edges d ∧ source d.r e ∈ space d t ∧ target d.r e ∈ space d t :=
  MinorDatum.use_iff

theorem reverse : rev e ∈ links d t ↔ e ∈ links d t :=
  use_rev (r:=d.r) (A:=PairTags.tags d.I d.P d.y) (Y:=2^d.y) (i:=d.i)
    (C:=MinorPlace.clip (Z d)) (space d t)

theorem exact_rev (d : Data) (e : Edge d) : sharp d (rev e) = sharp d e := by
  have he : -e.1.2.2 = (e.1.1.1:ℤ)-e.1.1.2 ↔ e.1.2.2 = (e.1.1.2:ℤ)-e.1.1.1 := by omega
  simp only [sharp,rev,he]

theorem rough_rev (d : Data) (e : Edge d) : rough d (rev e) = rough d e := rfl

private theorem rate (d : Data) (e : Edge d) : 0 ≤ MinorGraph.rate d.i e.1.2.1 := by
  have h := zero_lt_one.trans_le (MinorVertex.one_le d.hf)
  unfold MinorGraph.rate
  positivity

theorem nonneg (d : Data) (e : Edge d) : 0 ≤ sharp d e ∧ 0 ≤ rough d e := by
  refine ⟨mul_nonneg (rate d e) ?_,mul_nonneg (rate d e) (by positivity)⟩
  split <;> norm_num

theorem major (he : e ∈ links d t) :
    ‖(graph d t).k e‖ ≤ sharp d e + rough d e := by
  have hf := (mem.mp he).1
  obtain ⟨hlabel,_⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hf).1
  obtain ⟨hp,hd⟩ := Finset.mem_product.mp hlabel
  have hw := (Finset.mem_product.mp hd).2
  obtain ⟨ha,hc⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
  have ha' := PairTags.bounds d.hf d.hg _ _ ha
  have hc' := PairTags.bounds d.hf d.hg _ _ hc
  have h := MinorKernel.bound (by have := d.hb; omega : 1 ≤ d.b) (by positivity)
    (MinorKernel.modulus d.box) ⟨ha'.2.1,ha'.2.2.1⟩ ⟨hc'.2.1,hc'.2.2.1⟩ hw
  change ‖factor d.b (2^d.y) d.i e‖ ≤ _
  rw [factor,norm_mul,Complex.norm_real,Real.norm_of_nonneg (rate d e),sharp,rough,← mul_add]
  exact mul_le_mul_of_nonneg_left h (rate d e)

end BPSW.MinorEdgeWeights

#check @BPSW.MinorEdgeWeights.mem
#check @BPSW.MinorEdgeWeights.reverse
#check @BPSW.MinorEdgeWeights.exact_rev
#check @BPSW.MinorEdgeWeights.rough_rev
#check @BPSW.MinorEdgeWeights.nonneg
#check @BPSW.MinorEdgeWeights.major
#print axioms BPSW.MinorEdgeWeights.mem
#print axioms BPSW.MinorEdgeWeights.reverse
#print axioms BPSW.MinorEdgeWeights.exact_rev
#print axioms BPSW.MinorEdgeWeights.rough_rev
#print axioms BPSW.MinorEdgeWeights.nonneg
#print axioms BPSW.MinorEdgeWeights.major
