import BPSW.TestOverlap
import BPSW.ConductorScale

set_option Elab.async false
open scoped BigOperators Classical
open BPSW.JointBernoulli BPSW.MasterBernoulli

namespace BPSW.TestUnion

variable {β : Type*}

private theorem combo (S : Finset β) (p : β → ℝ) (u v : ℝ) (f g : Finset β → ℝ) :
    expectation S p (fun A => u * f A + v * g A) =
      u * expectation S p f + v * expectation S p g := by
  simp only [expectation, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1 <;> exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

/-- Two independent draws at arbitrary label-specific rates. -/
theorem union (M : Finset β) (p q : β → ℝ) (f : Finset β → ℝ) :
    expectation M p (fun a => expectation M q (fun b => f (a ∪ b))) =
      expectation M (fun i => 1 - (1 - p i) * (1 - q i)) f := by
  induction M using Finset.induction_on generalizing f with
  | empty => simp [expectation, bernoulliWeight]
  | @insert x S hx ih =>
    have h₁ (A B : Finset β) : insert x A ∪ B = insert x (A ∪ B) := by
      ext; simp
    have h₂ (A B : Finset β) : A ∪ insert x B = insert x (A ∪ B) := by
      ext; simp
    simp only [expectation_insert hx, h₁, h₂, Finset.insert_idem, combo]
    rw [ih f, ih (fun A => f (insert x A))]
    ring

theorem contains (M U : Finset β) (p : β → ℝ) (hu : U ⊆ M) :
    (∑ a ∈ M.powerset, ∑ b ∈ M.powerset, bernoulliWeight M p a *
      bernoulliWeight M p b * (if U ⊆ a ∪ b then (1 : ℝ) else 0)) =
      ∏ i ∈ U, (1 - (1 - p i) * (1 - p i)) := by
  have he := union M p p (fun c => if U ⊆ c then (1 : ℝ) else 0)
  rw [← MasterThinning.sum_containing_eq_prod M U _ hu]
  simpa only [expectation, Finset.mul_sum, mul_assoc, Finset.sum_filter, mul_ite, mul_one,
    mul_zero] using he

/-- The probability of containing at least one of a family of supports.
Supports may overlap each other. -/
theorem family {α : Type*} (M : Finset β) (p : β → ℝ)
    (hp : ∀ i ∈ M, 0 ≤ p i ∧ p i ≤ 1) (S : Finset α) (U : α → Finset β)
    (hu : ∀ d ∈ S, U d ⊆ M) {C : ℝ}
    (hc : ∀ d ∈ S, (∏ i ∈ U d, (2 * p i)) ≤ C) :
    (∑ a ∈ M.powerset, ∑ b ∈ M.powerset, bernoulliWeight M p a *
      bernoulliWeight M p b * (if ∃ d ∈ S, U d ⊆ a ∪ b then (1 : ℝ) else 0)) ≤
      S.card * C := by
  let w := bernoulliWeight M p
  let I (a b : Finset β) (d : α) : ℝ := if U d ⊆ a ∪ b then 1 else 0
  calc
    _ ≤ ∑ a ∈ M.powerset, ∑ b ∈ M.powerset, ∑ d ∈ S, w a * w b * I a b d := by
      apply Finset.sum_le_sum
      intro a ha
      apply Finset.sum_le_sum
      intro b hb
      rw [← Finset.mul_sum]
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg (positive hp a ha) (positive hp b hb))
      have nn (d) (_ : d ∈ S) : 0 ≤ I a b d := by unfold I; split <;> simp
      split
      · next h =>
          obtain ⟨d,hd,hsub⟩ := h
          simpa [I,hsub] using Finset.single_le_sum nn hd
      · exact Finset.sum_nonneg nn
    _ = ∑ d ∈ S, ∑ a ∈ M.powerset, ∑ b ∈ M.powerset, w a * w b * I a b d := by
      rw [Finset.sum_comm (s := S)]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ ≤ _ := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      apply Finset.sum_le_sum
      intro d hd
      unfold I w
      rw [contains M _ p (hu d hd)]
      refine le_trans ?_ (hc d hd)
      apply Finset.prod_le_prod
      · intro i hi
        obtain ⟨hl,hr⟩ := hp i (hu d hd hi)
        nlinarith
      · intro i _
        nlinarith [sq_nonneg (p i)]

end BPSW.TestUnion

#check @BPSW.TestUnion.union
#check @BPSW.TestUnion.contains
#check @BPSW.TestUnion.family
#print axioms BPSW.TestUnion.union
#print axioms BPSW.TestUnion.contains
#print axioms BPSW.TestUnion.family
