import BPSW.MasterAverage

set_option Elab.async false

open scoped BigOperators Classical
open BPSW.MasterBernoulli BPSW.JointBernoulli

namespace BPSW.HitMoment

variable {ι β : Type*}

/-- The points whose entire label sets were selected. -/
noncomputable def points (I : Finset ι) (labels : ι → Finset β) (a : Finset β) : Finset ι :=
  I.filter fun i => labels i ⊆ a

/-- The probability sum for ordered pairs of points, including the diagonal. -/
noncomputable def second (I : Finset ι) (labels : ι → Finset β) (p : β → ℝ) : ℝ :=
  ∑ i ∈ I, ∑ j ∈ I, ∏ r ∈ labels i ∪ labels j, p r

private theorem expectation_contains (M U : Finset β) (p : β → ℝ) (h : U ⊆ M) :
    expectation M p (fun a => if U ⊆ a then 1 else 0) = ∏ r ∈ U, p r := by
  simpa only [expectation, Finset.sum_filter, mul_ite, mul_one, mul_zero] using
    MasterThinning.sum_containing_eq_prod M U p h

private theorem expectation_sum (M : Finset β) (p : β → ℝ) (I : Finset ι)
    (f : ι → Finset β → ℝ) :
    expectation M p (fun a => ∑ i ∈ I, f i a) = ∑ i ∈ I, expectation M p (f i) := by
  simp only [expectation, Finset.mul_sum]
  exact Finset.sum_comm

private theorem points_card (I : Finset ι) (labels : ι → Finset β) (a : Finset β) :
    ((points I labels a).card : ℝ) = ∑ i ∈ I, if labels i ⊆ a then 1 else 0 := by
  rw [← Finset.sum_filter]
  simp [points]

private theorem points_card_sq (I : Finset ι) (labels : ι → Finset β) (a : Finset β) :
    ((points I labels a).card : ℝ) ^ 2 =
      ∑ i ∈ I, ∑ j ∈ I, if labels i ∪ labels j ⊆ a then 1 else 0 := by
  rw [points_card, pow_two, Finset.sum_mul]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases hi : labels i ⊆ a <;> by_cases hj : labels j ⊆ a <;>
    simp [Finset.union_subset_iff, hi, hj]

/-- The expected number of hits is the sum of the individual inclusion weights. -/
theorem mean (M : Finset β) (I : Finset ι) (labels : ι → Finset β) (p : β → ℝ)
    (h : ∀ i ∈ I, labels i ⊆ M) :
    expectation M p (fun a => ((points I labels a).card : ℝ)) =
      ∑ i ∈ I, ∏ r ∈ labels i, p r := by
  simp only [points_card, expectation_sum]
  exact Finset.sum_congr rfl fun i hi => expectation_contains M (labels i) p (h i hi)

/-- The second moment uses the union of the labels of each ordered pair. -/
theorem sq (M : Finset β) (I : Finset ι) (labels : ι → Finset β) (p : β → ℝ)
    (h : ∀ i ∈ I, labels i ⊆ M) :
    expectation M p (fun a => ((points I labels a).card : ℝ) ^ 2) = second I labels p := by
  simp only [points_card_sq, expectation_sum, second]
  apply Finset.sum_congr rfl
  intro i hi
  exact Finset.sum_congr rfl fun j hj =>
    expectation_contains M (labels i ∪ labels j) p (Finset.union_subset (h i hi) (h j hj))

/-- The centered second moment is the second raw moment minus the squared mean. -/
theorem variance (M : Finset β) (I : Finset ι) (labels : ι → Finset β) (p : β → ℝ)
    (h : ∀ i ∈ I, labels i ⊆ M) :
    expectation M p (fun a =>
      (((points I labels a).card : ℝ) - (∑ i ∈ I, ∏ r ∈ labels i, p r)) ^ 2) =
      second I labels p - (∑ i ∈ I, ∏ r ∈ labels i, p r) ^ 2 := by
  let μ := ∑ i ∈ I, ∏ r ∈ labels i, p r
  let c (a : Finset β) : ℝ := (points I labels a).card
  let w := bernoulliWeight M p
  have hs : (∑ a ∈ M.powerset, w a * (c a) ^ 2) = second I labels p := sq M I labels p h
  have hm : (∑ a ∈ M.powerset, w a * c a) = μ := mean M I labels p h
  have hw : (∑ a ∈ M.powerset, w a) = 1 := total M p
  have hExpand (a : Finset β) :
      w a * (c a - μ) ^ 2 = w a * (c a) ^ 2 - (w a * c a) * (2 * μ) + w a * μ ^ 2 := by
    ring
  change (∑ a ∈ M.powerset, w a * (c a - μ) ^ 2) = second I labels p - μ ^ 2
  simp_rw [hExpand, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul]
  rw [hs, hm, hw]
  ring

end BPSW.HitMoment

#check @BPSW.HitMoment.mean
#check @BPSW.HitMoment.sq
#check @BPSW.HitMoment.variance
#print axioms BPSW.HitMoment.mean
#print axioms BPSW.HitMoment.sq
#print axioms BPSW.HitMoment.variance
