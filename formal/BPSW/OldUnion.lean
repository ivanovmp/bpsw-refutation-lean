import BPSW.JointBernoulli
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

set_option Elab.async false
open scoped BigOperators Classical
namespace BPSW.OldUnion

open JointBernoulli
variable {ι : Type*}

noncomputable def avg (S : Finset ι) (p : ℝ) (f : Finset ι → ℝ) : ℝ :=
  ∑ A ∈ S.powerset, bernoulliWeight S (fun _ => p) A * f A

theorem avg_insert {x : ι} {S : Finset ι} (hx : x ∉ S) (p : ℝ) (f : Finset ι → ℝ) :
    avg (insert x S) p f = (1-p) * avg S p f + p * avg S p (fun A => f (insert x A)) := by
  unfold avg
  rw [Finset.sum_powerset_insert hx, Finset.mul_sum, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun A hA => ?_
    have ha := Finset.notMem_mono (Finset.mem_powerset.mp hA) hx
    have hs : insert x S \ A = insert x (S \ A) := by
      ext y
      by_cases hy : y = x <;> simp [hy, ha]
    rw [bernoulliWeight, hs, Finset.prod_insert (by simp [hx]), bernoulliWeight]
    ring
  · refine Finset.sum_congr rfl fun A hA => ?_
    have ha := Finset.notMem_mono (Finset.mem_powerset.mp hA) hx
    have hs : insert x S \ insert x A = S \ A := by
      ext y
      by_cases hy : y = x <;> simp [hy, hx]
    rw [bernoulliWeight, hs, Finset.prod_insert ha, bernoulliWeight]
    ring

private theorem avg_combo (S : Finset ι) (p u v : ℝ) (f g : Finset ι → ℝ) :
    avg S p (fun A => u * f A + v * g A) = u * avg S p f + v * avg S p g := by
  simp only [avg, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1 <;> exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

/-- The union of two independent subsets selected at rates p and q
has independent inclusion probabilities 1 - (1-p)(1-q). -/
theorem avg_union (S : Finset ι) (p q : ℝ) (f : Finset ι → ℝ) :
    avg S p (fun A => avg S q (fun B => f (A ∪ B))) =
      avg S (1 - (1-p)*(1-q)) f := by
  induction S using Finset.induction_on generalizing f with
  | empty => simp [avg, bernoulliWeight]
  | @insert x S hx ih =>
    have h₁ (A B : Finset ι) : insert x A ∪ B = insert x (A ∪ B) := by
      ext; simp
    have h₂ (A B : Finset ι) : A ∪ insert x B = insert x (A ∪ B) := by
      ext; simp
    simp only [avg_insert hx, h₁, h₂, Finset.insert_idem, avg_combo]
    rw [ih f, ih (fun A => f (insert x A))]
    ring

theorem avg_zero (S : Finset ι) (f : Finset ι → ℝ) : avg S 0 f = f ∅ := by
  induction S using Finset.induction_on with
  | empty => simp [avg, bernoulliWeight]
  | @insert x S hx ih => simp only [avg_insert hx, ih, sub_zero, one_mul, zero_mul, add_zero]

theorem avg_mono (S : Finset ι) {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1)
    {f g : Finset ι → ℝ} (h : ∀ A ⊆ S, f A ≤ g A) : avg S p f ≤ avg S p g := by
  refine Finset.sum_le_sum fun A hA => mul_le_mul_of_nonneg_left (h A (Finset.mem_powerset.mp hA)) ?_
  exact mul_nonneg (Finset.prod_nonneg (fun _ _ => hp))
    (Finset.prod_nonneg (fun _ _ => sub_nonneg.mpr hp1))

end BPSW.OldUnion

#check @BPSW.OldUnion.avg_insert
#print axioms BPSW.OldUnion.avg_insert
#check @BPSW.OldUnion.avg_union
#print axioms BPSW.OldUnion.avg_union
#check @BPSW.OldUnion.avg_zero
#print axioms BPSW.OldUnion.avg_zero
#check @BPSW.OldUnion.avg_mono
#print axioms BPSW.OldUnion.avg_mono
