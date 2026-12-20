import BPSW.MinorSquareTail
import Mathlib.Data.Nat.Squarefree
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.MinorSieveError


def val (S : Finset ℕ) := ∏ p ∈ S, p
noncomputable def weight (i : ℕ) : ℝ := 1/(i:ℝ)^2
variable {S : Finset ℕ} {R : ℕ}

theorem inject (hs : ∀ p ∈ S, p.Prime) : Set.InjOn val ↑S.powerset := by
  have e (T) (ht : T ∈ S.powerset) : (val T).primeFactors = T :=
    Nat.primeFactors_prod fun p hp => hs p (Finset.mem_powerset.mp ht hp)
  intro T ht U hu he
  exact (e _ ht).symm.trans ((congrArg Nat.primeFactors he).trans (e _ hu))

theorem total (hs : ∀ p ∈ S, p.Prime) :
    (∑ T ∈ S.powerset, weight (val T)) ≤ 2 := by
  rw [← Finset.sum_image (f:=weight) (inject hs)]
  refine MinorSquareTail.total _ ?_
  intro i hi
  obtain ⟨T,ht,rfl⟩ := Finset.mem_image.mp hi
  exact Finset.prod_pos fun p hp => (hs p (Finset.mem_powerset.mp ht hp)).pos

theorem tail (hs : ∀ p ∈ S, p.Prime) (hr : 0 < R) :
    (∑ T ∈ S.powerset.filter (fun T => R < val T), weight (val T)) ≤ 1/(R:ℝ) := by
  have hi := (inject hs).mono (Finset.coe_subset.mpr
    (Finset.filter_subset (fun T => R < val T) S.powerset))
  rw [← Finset.sum_image (f:=weight) hi]
  refine MinorSquareTail.tail hr _ ?_
  intro i hi
  obtain ⟨T,ht,rfl⟩ := Finset.mem_image.mp hi
  exact (Finset.mem_filter.mp ht).2

theorem bound (hs : ∀ p ∈ S, p.Prime) (hr : 0 < R)
    (f : Finset ℕ → ℝ) {E B : ℝ} (he : 0 ≤ E) (hb : 0 ≤ B)
    (h1 : ∀ T ∈ S.powerset, val T ≤ R → |f T| ≤ weight (val T)*E)
    (h2 : ∀ T ∈ S.powerset, R < val T → |f T| ≤ weight (val T)*B) :
    |∑ T ∈ S.powerset, f T| ≤ 2*E + 1/(R:ℝ)*B := by
  calc
    _ ≤ ∑ T ∈ S.powerset, |f T| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ T ∈ S.powerset, (weight (val T)*E +
        if R < val T then weight (val T)*B else 0) := by
      refine Finset.sum_le_sum fun T ht => ?_
      split
      · rename_i h
        exact (h2 T ht h).trans (le_add_of_nonneg_left
          (mul_nonneg (by unfold weight; positivity) he))
      · rename_i h
        rw [add_zero]
        exact h1 T ht (le_of_not_gt h)
    _ ≤ _ := by
      rw [Finset.sum_add_distrib,← Finset.sum_filter,← Finset.sum_mul,← Finset.sum_mul]
      exact add_le_add (mul_le_mul_of_nonneg_right (total hs) he)
        (mul_le_mul_of_nonneg_right (tail hs hr) hb)

end BPSW.MinorSieveError

#check @BPSW.MinorSieveError.inject
#check @BPSW.MinorSieveError.total
#check @BPSW.MinorSieveError.tail
#check @BPSW.MinorSieveError.bound
#print axioms BPSW.MinorSieveError.inject
#print axioms BPSW.MinorSieveError.total
#print axioms BPSW.MinorSieveError.tail
#print axioms BPSW.MinorSieveError.bound
