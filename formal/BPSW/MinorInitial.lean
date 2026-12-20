import BPSW.MinorFrequency
import BPSW.MinorInitialSupport

set_option Elab.async false

open scoped BigOperators Classical

namespace BPSW.MinorInitial

open MinorAction (energy)
open MinorIdealSum (startVec)
open MinorMidpoint (Point Site Choice space active)
open MinorModel (omegaSet)
open MinorEnvironment (observed)
open MinorNormal (finish)
open MinorTarget (width)
open MinorArray (Arr total)

theorem bound (d : MinorCase.Data) (t : Point) :
    (∑ ω ∈ omegaSet d, energy (active d (t,ω))
      (MinorFactor.mass d.I d.P (width d.b+1)) (startVec finish)) ≤
      ((omegaSet d).card:ℝ) := by
  let X := (space d t).filter finish
  let O := omegaSet d
  let w := MinorFactor.mass d.I d.P (width d.b+1)
  have hV : 0 ≤ MinorProb.V d.I d.P := zero_le_one.trans (MinorVertex.one_le d.hf)
  have hw : 0 ≤ w := div_nonneg zero_le_one (pow_nonneg hV _)
  have hO : 0 < (O.card:ℝ) := by
    exact_mod_cast (Finset.card_pos.mpr
      (show O.Nonempty from ⟨fun _ => 0, Finset.mem_univ _⟩))
  have hg : 1 ≤ BandGrid.g 8000 d.b := (by decide : 1 ≤ 244).trans d.hg
  have huniq (a : Site d) (ha : a ∈ X) : MinorArray.Unique a.1 := by
    have hspace : a ∈ space d t := (Finset.mem_filter.mp ha).1
    have hbase : a ∈ MinorTemplate.base d.I d.P (width d.b+1) (MinorCase.Z d) :=
      (Finset.mem_filter.mp hspace).1
    exact (Finset.mem_filter.mp hbase).2.1
  have occurrence (a : Site d) (ha : a ∈ X) :
      ((O.filter (observed a)).card:ℝ) ≤ (O.card:ℝ)*(1/(total a.1:ℝ)) := by
    by_cases h : ∃ ω : Choice d, observed a ω
    · obtain ⟨ω, hω⟩ := h
      have hag : MinorAgreement.agree {a} ω := by
        intro x hx
        have he := Finset.mem_singleton.mp hx
        subst x
        exact hω
      have hset : O.filter (observed a) = O.filter (MinorAgreement.agree {a}) := by
        ext η
        simp only [Finset.mem_filter, MinorAgreement.agree, Finset.mem_singleton, forall_eq]
      have hfrac : ((O.filter (MinorAgreement.agree {a})).card:ℝ)/O.card =
          MinorAgreement.density {a} := MinorAgreement.fraction hag
      rw [← hset, MinorAgreement.density, MinorInitialSupport.support_singleton] at hfrac
      have hb := MinorInitialSupport.weight d.hf hg a.1 (huniq a ha)
      exact ((div_le_iff₀ hO).mp (hfrac.trans_le hb)).trans_eq (mul_comm _ _)
    · have hset : O.filter (observed a) = ∅ :=
        Finset.eq_empty_iff_forall_notMem.mpr
          (fun ω hω => h ⟨ω, (Finset.mem_filter.mp hω).2⟩)
      rw [hset, Finset.card_empty, Nat.cast_zero]
      positivity
  have occ_weighted (a : Site d) (ha : a ∈ X) :
      w*((O.filter (observed a)).card:ℝ) ≤ (O.card:ℝ)*MinorProb.prob a.1 := by
    refine (mul_le_mul_of_nonneg_left (occurrence a ha) hw).trans_eq ?_
    simp only [w, MinorFactor.mass, MinorProb.prob, ← div_div]
    ring
  have hprob : (∑ a ∈ X, MinorProb.prob a.1) ≤ 1 := by
    have hinj : Set.InjOn Prod.fst (X : Set (Site d)) := by
      intro a ha b hb he
      have hfa : a.2 = (1,0) := (Finset.mem_filter.mp ha).2
      have hfb : b.2 = (1,0) := (Finset.mem_filter.mp hb).2
      exact Prod.ext he (hfa.trans hfb.symm)
    calc
      _ = ∑ A ∈ X.image Prod.fst, MinorProb.prob A := by rw [Finset.sum_image hinj]
      _ ≤ ∑ A : Arr d.I d.P (width d.b+1), MinorProb.prob A :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun A _ _ => div_nonneg zero_le_one
            (mul_nonneg (pow_nonneg hV _) (Nat.cast_nonneg (total A))))
      _ = 1 := MinorProb.mass d.hf _
  have henergy (ω : Choice d) : energy (active d (t,ω)) w (startVec finish) =
      w*∑ a ∈ X, if observed a ω then (1:ℝ) else 0 := by
    rw [MinorAction.energy]
    apply congrArg (w * ·)
    simp only [MinorMidpoint.active, X, Finset.sum_filter]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases ho : observed a ω <;> by_cases hf : finish a <;>
      simp [startVec, ho, hf]
  calc
    _ = ∑ ω ∈ O, w*∑ a ∈ X, if observed a ω then (1:ℝ) else 0 :=
      Finset.sum_congr rfl fun ω _ => henergy ω
    _ = ∑ a ∈ X, w*((O.filter (observed a)).card:ℝ) := by
      rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]
      apply congrArg (w * ·)
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    _ ≤ ∑ a ∈ X, (O.card:ℝ)*MinorProb.prob a.1 := Finset.sum_le_sum occ_weighted
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hprob hO.le

end BPSW.MinorInitial

#check @BPSW.MinorInitial.bound
#print axioms BPSW.MinorInitial.bound
