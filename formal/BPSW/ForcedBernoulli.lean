import BPSW.MasterBernoulli

set_option Elab.async false

open scoped BigOperators Classical

namespace BPSW.ForcedBernoulli

open JointBernoulli MasterBernoulli

variable {α : Type*}

private theorem expectation_congr {M : Finset α} (p : α → ℝ)
    {f g : Finset α → ℝ} (h : ∀ A ⊆ M, f A = g A) :
    expectation M p f = expectation M p g := by
  unfold expectation
  exact Finset.sum_congr rfl fun A hA =>
    congrArg (bernoulliWeight M p A * ·) (h A (Finset.mem_powerset.mp hA))

/-- The weighted law on outcomes containing U is the full Bernoulli
law with U forced into the selected subset, times the weight of forcing U. -/
theorem expectation_indicator (M U : Finset α) (hUM : U ⊆ M)
    (p : α → ℝ) (f : Finset α → ℝ) :
    expectation M p (fun A => if U ⊆ A then f A else 0) =
      (∏ i ∈ U, p i) * expectation M p (fun A => f (A ∪ U)) := by
  induction M using Finset.induction_on generalizing U f with
  | empty =>
    have hU : U = ∅ := Finset.subset_empty.mp hUM
    simp [hU, expectation, bernoulliWeight]
  | @insert x S hx ih =>
    rw [expectation_insert hx, expectation_insert hx]
    have hErase : U.erase x ⊆ S := Finset.subset_insert_iff.mp hUM
    have hInsert : expectation S p (fun A => if U ⊆ insert x A then f (insert x A) else 0) =
        (∏ i ∈ U.erase x, p i) *
          expectation S p (fun A => f (insert x (A ∪ U.erase x))) := by
      simp_rw [Finset.subset_insert_iff]
      exact ih (U.erase x) hErase (fun A => f (insert x A))
    by_cases hxU : x ∈ U
    · have hZero : expectation S p (fun A => if U ⊆ A then f A else 0) = 0 := by
        calc
          _ = expectation S p (fun _ => 0) :=
            expectation_congr p fun A hAS =>
              if_neg (fun hUA => hx (hAS (hUA hxU)))
          _ = _ := by simp [expectation]
      have hWeights : (∏ i ∈ U, p i) = p x * ∏ i ∈ U.erase x, p i := by
        nth_rw 1 [← Finset.insert_erase hxU]
        rw [Finset.prod_insert (Finset.notMem_erase _ _)]
      have hUnionErase (A : Finset α) : insert x (A ∪ U.erase x) = A ∪ U := by
        rw [← Finset.union_insert, Finset.insert_erase hxU]
      have hUnionInsert (A : Finset α) : insert x A ∪ U = A ∪ U := by
        rw [Finset.insert_union, Finset.insert_eq_of_mem (Finset.mem_union.mpr (.inr hxU))]
      rw [hZero, hInsert, hWeights]
      simp_rw [hUnionErase, hUnionInsert]
      ring
    · have hUS := (Finset.subset_insert_iff_of_notMem hxU).mp hUM
      rw [Finset.erase_eq_of_notMem hxU] at hInsert
      rw [ih U hUS f, hInsert]
      simp_rw [Finset.insert_union]
      ring

/-- Summing over the Bernoulli outcomes containing U is equal to
forcing U in an unrestricted draw and multiplying by its inclusion weight. -/
theorem sum_forced (M U : Finset α) (hUM : U ⊆ M)
    (p : α → ℝ) (f : Finset α → ℝ) :
    (∑ A ∈ M.powerset.filter (fun A => U ⊆ A), bernoulliWeight M p A * f A) =
      (∏ i ∈ U, p i) * expectation M p (fun A => f (A ∪ U)) := by
  calc
    _ = expectation M p (fun A => if U ⊆ A then f A else 0) := by
      unfold expectation
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro A _
      by_cases h : U ⊆ A <;> simp [h]
    _ = _ := expectation_indicator M U hUM p f

end BPSW.ForcedBernoulli

#check @BPSW.ForcedBernoulli.expectation_indicator
#check @BPSW.ForcedBernoulli.sum_forced
#print axioms BPSW.ForcedBernoulli.expectation_indicator
#print axioms BPSW.ForcedBernoulli.sum_forced
