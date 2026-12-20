import BPSW.JointBernoulli
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

set_option Elab.async false
open scoped BigOperators Classical
namespace BPSW.MasterBernoulli

open JointBernoulli
variable {ι : Type*}

noncomputable def expectation (S : Finset ι) (p : ι → ℝ) (f : Finset ι → ℝ) : ℝ :=
  ∑ A ∈ S.powerset, bernoulliWeight S p A * f A

theorem expectation_insert {x : ι} {S : Finset ι} (hx : x ∉ S) (p : ι → ℝ) (f : Finset ι → ℝ) :
    expectation (insert x S) p f = (1-p x) * expectation S p f + p x * expectation S p (fun A => f (insert x A)) := by
  unfold expectation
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

private theorem expectation_combo (S : Finset ι) (p : ι → ℝ) (u v : ℝ) (f g : Finset ι → ℝ) :
    expectation S p (fun A => u * f A + v * g A) = u * expectation S p f + v * expectation S p g := by
  simp only [expectation, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1 <;> exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

/-- First selecting a master with position-dependent probabilities and
then independently thinning it gives the original product law. -/
theorem thin (S : Finset ι) (p q : ι → ℝ) (f : Finset ι → ℝ) :
    expectation S p (fun A => expectation A q f) =
    expectation S (fun i => p i * q i) f := by
  induction S using Finset.induction_on generalizing f with
  | empty => simp [expectation, bernoulliWeight]
  | @insert x S hx ih =>
    rw [expectation_insert hx, expectation_insert hx, ih]
    have he : expectation S p (fun A => expectation (insert x A) q f) =
        expectation S p (fun A => (1-q x) * expectation A q f +
          q x * expectation A q (fun J => f (insert x J))) := by
      unfold expectation
      refine Finset.sum_congr rfl fun A hA => ?_
      exact congrArg (fun z => bernoulliWeight S p A * z)
        (expectation_insert (Finset.notMem_mono (Finset.mem_powerset.mp hA) hx) q f)
    rw [he, expectation_combo, ih, ih]
    ring

theorem total (S : Finset ι) (p : ι → ℝ) :
    (∑ A ∈ S.powerset, bernoulliWeight S p A) = 1 := by
  unfold bernoulliWeight
  rw [← Finset.prod_add]
  simp

theorem positive {S : Finset ι} {p : ι → ℝ} (hp : ∀ i ∈ S, 0 ≤ p i ∧ p i ≤ 1)
    (A : Finset ι) (hA : A ∈ S.powerset) :
    0 ≤ bernoulliWeight S p A :=
  mul_nonneg (Finset.prod_nonneg (fun i hi => (hp i (Finset.mem_powerset.mp hA hi)).1))
    (Finset.prod_nonneg (fun i hi => sub_nonneg.mpr (hp i (Finset.mem_sdiff.mp hi).1).2))

theorem mean_card (S : Finset ι) (p : ι → ℝ) :
    expectation S p (fun A => (A.card : ℝ)) = ∑ i ∈ S, p i := by
  induction S using Finset.induction_on with
  | empty => simp [expectation]
  | @insert x S hx ih =>
    rw [expectation_insert hx, ih, Finset.sum_insert hx]
    have he : expectation S p (fun A => ((insert x A).card : ℝ)) =
        expectation S p (fun A => (A.card : ℝ)) + 1 := by
      unfold expectation
      rw [← total S p, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun A hA => ?_
      dsimp only
      rw [Finset.card_insert_of_notMem (Finset.notMem_mono (Finset.mem_powerset.mp hA) hx),
        Nat.cast_succ, mul_add, mul_one]
    rw [he, ih]
    ring

end BPSW.MasterBernoulli
#check @BPSW.MasterBernoulli.expectation_insert
#print axioms BPSW.MasterBernoulli.expectation_insert
#check @BPSW.MasterBernoulli.thin
#print axioms BPSW.MasterBernoulli.thin
#check @BPSW.MasterBernoulli.total
#print axioms BPSW.MasterBernoulli.total
#check @BPSW.MasterBernoulli.positive
#print axioms BPSW.MasterBernoulli.positive
#check @BPSW.MasterBernoulli.mean_card
#print axioms BPSW.MasterBernoulli.mean_card
