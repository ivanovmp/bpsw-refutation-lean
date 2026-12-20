import BPSW.MinorPlainInjection
import BPSW.MinorPositiveClosure
import BPSW.MinorIncomingWeight

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.MinorPlain


open BPSW.MinorCase BPSW.MinorMidpoint BPSW.MinorModel BPSW.MinorTarget
open BPSW.MinorLabel BPSW.MinorNormal BPSW.MinorEnvironment BPSW.MinorOrbit
open BPSW.MinorNetwork BPSW.MinorInitialSupport BPSW.MinorSwapMean
open BPSW.MinorInfluence BPSW.MinorVectorDegree BPSW.MinorFreshSlotsCore

open BPSW.MinorActualDegree BPSW.MinorArrowReverse

open BPSW.MinorEdgeWeights BPSW.MinorGated

open BPSW.MinorEdgeSplit BPSW.MinorProjective BPSW.MinorDifference

open BPSW.MinorOneCode BPSW.MinorPairPrice

open BPSW.MinorPlainInjection BPSW.MinorPositive
variable {d : Data} {t : Point}

private theorem inject {α β : Type} (A : Finset α) (B : Finset β)
    (j : α → β) (f : α → ℝ) (g : β → ℝ) (hn : ∀ b ∈ B, 0 ≤ g b)
    (hj : ∀ a ∈ A, j a ∈ B) (hi : Set.InjOn j A) (h : ∀ a ∈ A, f a ≤ g (j a)) :
    ∑ a ∈ A, f a ≤ ∑ b ∈ B, g b := by
  refine (Finset.sum_le_sum h).trans ?_
  rw [← Finset.sum_image hi]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.image_subset_iff.mpr hj) (fun a ha _ => hn a ha)

theorem sharp_bound (d : Data) (t : Point) : Plain d t (sharp d) 1 := by
  intro x _
  let A := (links d t).filter (fun e => source d.r e = x)
  let B := A.filter (fun e => e.1.2.2 = (e.1.1.2:ℤ)-e.1.1.1)
  have heq : (∑ e ∈ A, sharp d e * prob (incoming d e)) =
      ∑ e ∈ B, MinorGraph.rate d.i e.1.2.1 * prob (incoming d e) := by
    unfold B
    conv_rhs => rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun e _ => by
      unfold sharp
      by_cases h : e.1.2.2 = (e.1.1.2:ℤ)-e.1.1.1 <;> simp [h]
  rw [heq,← MinorPlainInjection.total d]
  refine inject _ _ (record d) _ _ (fun y _ => MinorPlainInjection.nonneg d y)
    (fun _ _ => Finset.mem_univ _) ?_ (fun _ he =>
      MinorIncomingWeight.bound (t:=t) (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).1)
  intro a ha b hb hab
  obtain ⟨ha,hza⟩ := Finset.mem_filter.mp ha
  obtain ⟨hb,hzb⟩ := Finset.mem_filter.mp hb
  obtain ⟨ha,hsa⟩ := Finset.mem_filter.mp ha
  obtain ⟨hb,hsb⟩ := Finset.mem_filter.mp hb
  exact sharp_injective ha hb (hsa.trans hsb.symm) hab hza hzb

theorem rough_bound (d : Data) (t : Point) :
    Plain d t (rough d) (15*(d.b:ℝ)^192) := by
  intro x _
  let Y := 2^d.y
  have hy : 0 < Y := by unfold Y; positivity
  let r : ℝ := 5*(d.b:ℝ)^192/(Y:ℝ)
  have hr : 0 ≤ r := by unfold r; positivity
  let A := (links d t).filter (fun e => source d.r e = x)
  let B : Finset (DrawTag d × ℤ) := Finset.univ ×ˢ MinorKernel.window Y
  let J (e : Edge d) := (record d e,e.1.2.2)
  let g (z : DrawTag d × ℤ) := chance d z.1 * r
  have sub (e) (he : e ∈ A) : J e ∈ B := by
    have h := (mem.mp (Finset.mem_filter.mp he).1).1
    have ht := (Finset.mem_product.mp (Finset.mem_filter.mp h).1).1
    exact Finset.mem_product.mpr ⟨Finset.mem_univ _,
      (Finset.mem_product.mp (Finset.mem_product.mp ht).2).2⟩
  have hi : Set.InjOn J A := by
    intro a ha b hb hab
    obtain ⟨ha,hs⟩ := Finset.mem_filter.mp ha
    obtain ⟨hb,hs'⟩ := Finset.mem_filter.mp hb
    exact MinorPlainInjection.injective ha hb (hs.trans hs'.symm)
      (congrArg Prod.fst hab) (congrArg (fun z : DrawTag d × ℤ => z.2) hab)
  refine le_trans (inject A B J _ g (fun _ _ =>
    mul_nonneg (MinorPlainInjection.nonneg _ _) hr) sub hi ?_) ?_
  · intro e he
    rw [rough,mul_right_comm]
    exact mul_le_mul_of_nonneg_right (MinorIncomingWeight.bound (d:=d) (t:=t) (e:=e)
      (Finset.mem_filter.mp he).1) hr
  · have hcard : (MinorKernel.window Y).card ≤ 3*Y := by
      rw [MinorKernel.window,Int.card_Icc]
      omega
    unfold B g
    rw [Finset.sum_product,Finset.sum_comm]
    simp only [← Finset.sum_mul,MinorPlainInjection.total,one_mul,Finset.sum_const,nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right (by exact_mod_cast hcard :
      ((MinorKernel.window Y).card:ℝ) ≤ 3*Y) hr).trans_eq ?_
    unfold r
    field_simp
    ring

end BPSW.MinorPlain

#check @BPSW.MinorPlain.sharp_bound
#check @BPSW.MinorPlain.rough_bound
#print axioms BPSW.MinorPlain.sharp_bound
#print axioms BPSW.MinorPlain.rough_bound
