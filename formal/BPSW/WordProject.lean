import BPSW.WordLabels
import BPSW.MasterAverage

set_option Elab.async false

open scoped BigOperators Classical
open BPSW.TestSpectrum BPSW.WordLabels
open BPSW.MasterAverage BPSW.MasterBernoulli BPSW.JointBernoulli

namespace BPSW.WordProject

variable {α β : Type*}

private theorem expectation_filter_preimage (S : Finset α) (M : Finset β)
    (tag : α → β) (htag : Function.Injective tag)
    (hM : ∀ r ∈ S, tag r ∈ M) (p : β → ℝ) (f : Finset α → ℝ) :
    expectation M p (fun A => f (S.filter fun r => tag r ∈ A)) =
      expectation S (fun r => p (tag r)) f := by
  induction S using Finset.induction_on generalizing M f with
  | empty =>
    simp only [Finset.filter_empty]
    unfold expectation
    rw [← Finset.sum_mul, total, one_mul]
    simp [bernoulliWeight]
  | @insert r S hr ih =>
    let M' := M.erase (tag r)
    have hErase : tag r ∉ M' := Finset.notMem_erase _ _
    have hIns : insert (tag r) M' = M :=
      Finset.insert_erase (hM r (Finset.mem_insert_self r S))
    have hSmall : ∀ s ∈ S, tag s ∈ M' := by
      intro s hs
      exact Finset.mem_erase.mpr
        ⟨fun h => hr (htag h ▸ hs), hM s (Finset.mem_insert_of_mem hs)⟩
    have hAbsent (A : Finset β) (hA : A ∈ M'.powerset) :
        (insert r S).filter (fun s => tag s ∈ A) = S.filter (fun s => tag s ∈ A) := by
      have hNot : tag r ∉ A := fun h => hErase (Finset.mem_powerset.mp hA h)
      ext s
      by_cases h : s = r
      · subst s
        simp [hNot]
      · simp [h]
    have hPresent (A : Finset β) :
        (insert r S).filter (fun s => tag s ∈ insert (tag r) A) =
          insert r (S.filter (fun s => tag s ∈ A)) := by
      ext s
      by_cases h : s = r
      · subst s
        simp
      · have hne : tag s ≠ tag r := fun he => h (htag he)
        simp [h, hne]
    have ha :
        expectation M' p (fun A => f ((insert r S).filter fun s => tag s ∈ A)) =
          expectation S (fun s => p (tag s)) f := by
      calc
        _ = expectation M' p (fun A => f (S.filter fun s => tag s ∈ A)) := by
          unfold expectation
          exact Finset.sum_congr rfl fun A hA => by simp only [hAbsent A hA]
        _ = _ := ih M' hSmall f
    have hb :
        expectation M' p (fun A => f ((insert r S).filter fun s => tag s ∈ insert (tag r) A)) =
          expectation S (fun s => p (tag s)) (fun J => f (insert r J)) := by
      calc
        _ = expectation M' p (fun A => f (insert r (S.filter fun s => tag s ∈ A))) := by
          simp only [hPresent]
        _ = _ := ih M' hSmall (fun J => f (insert r J))
    rw [← hIns, expectation_insert hErase, expectation_insert hr, ha, hb]

/-- Every payoff that depends only on the chosen prime labels has the same
expectation after discarding all other coins. -/
theorem expectation_high {M : Finset β} (l : Labels M) (p : β → ℝ)
    (f : Finset ℕ → ℝ) :
    expectation M p (fun a => f (high l a)) =
      expectation l.S (fun r => p (l.tag r)) f :=
  expectation_filter_preimage l.S M l.tag l.left.injective l.mem p f

private theorem chance_eq_expectation (M : Finset α) (p : α → ℝ) (event : Finset α → Prop) :
    chance M p event = expectation M p (fun A => if event A then 1 else 0) := by
  simp [chance, expectation, Finset.sum_filter]

/-- The selected prime labels have their original independent Bernoulli law. -/
theorem chance_high {M : Finset β} (l : Labels M) (p : β → ℝ) (e : Finset ℕ → Prop) :
    chance M p (fun a => e (high l a)) = chance l.S (fun r => p (l.tag r)) e := by
  simpa only [chance_eq_expectation] using
    expectation_high l p (fun a => if e a then 1 else 0)

/-- If a full experiment's success implies an event on its prime labels,
the marginal probability of that event bounds the success probability. -/
theorem chance_le_high {M : Finset β} (l : Labels M) (p : β → ℝ)
    (hp : ∀ i ∈ M, 0 ≤ p i ∧ p i ≤ 1) (good : Finset β → Prop) (e : Finset ℕ → Prop)
    (hgood : ∀ a ∈ M.powerset, good a → e (high l a)) :
    chance M p good ≤ chance l.S (fun r => p (l.tag r)) e := by
  rw [← chance_high l p e]
  unfold chance
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro a ha
    obtain ⟨hA, hG⟩ := Finset.mem_filter.mp ha
    exact Finset.mem_filter.mpr ⟨hA, hgood a hA hG⟩
  · intro a ha _
    exact positive hp a (Finset.mem_filter.mp ha).1

end BPSW.WordProject

#check @BPSW.WordProject.expectation_high
#check @BPSW.WordProject.chance_high
#check @BPSW.WordProject.chance_le_high
#print axioms BPSW.WordProject.expectation_high
#print axioms BPSW.WordProject.chance_high
#print axioms BPSW.WordProject.chance_le_high
