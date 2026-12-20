import BPSW.MinorSquareTail
import Mathlib.Algebra.Order.BigOperators.Group.Finset

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.MinorScore


def Cuts (P : ℝ → Prop) (K : ℕ) :=
  ∃ g : ℝ → ℕ, Monotone g ∧ (∀ a, g a ≤ K) ∧
    ∀ a b, g a = g b → (P a ↔ P b)

variable {P Q : ℝ → Prop} {K L : ℕ}

theorem mono (h : ∀ a b, a ≤ b → P a → P b) : Cuts P 1 := by
  refine ⟨fun a => if P a then 1 else 0,?_,fun a => by dsimp; split <;> decide,?_⟩
  · intro a b hab
    dsimp
    split
    · rename_i ha
      rw [if_pos (h a b hab ha)]
    · exact Nat.zero_le _
  · intro a b
    dsimp
    by_cases ha : P a <;> by_cases hb : P b <;> simp [ha,hb]

theorem change (hp : Cuts P K) (h : ∀ x, P x ↔ Q x) : Cuts Q K := by
  rwa [← show P = Q from funext fun x => propext (h x)]

theorem anti (h : ∀ a b, a ≤ b → P b → P a) : Cuts P 1 :=
  by
    refine ⟨fun a => if P a then 0 else 1,?_,fun a => by dsimp; split <;> decide,?_⟩
    · intro a b hab
      dsimp
      by_cases hb : P b
      · rw [if_pos hb,if_pos (h a b hab hb)]
      · rw [if_neg hb]
        split <;> decide
    · intro a b
      dsimp
      by_cases ha : P a <;> by_cases hb : P b <;> simp [ha,hb]

theorem weaken (hp : Cuts P K) (h : K ≤ L) : Cuts P L := by
  obtain ⟨g,hg,hl,he⟩ := hp
  exact ⟨g,hg,fun x => (hl x).trans h,he⟩

theorem both (hp : Cuts P K) (hq : Cuts Q L) : Cuts (fun x => P x ∧ Q x) (K+L) := by
  obtain ⟨g,hg,hl,he⟩ := hp
  obtain ⟨f,hf,hr,hb⟩ := hq
  refine ⟨fun x => g x + f x,fun _ _ h => Nat.add_le_add (hg h) (hf h),
    fun x => Nat.add_le_add (hl x) (hr x),?_⟩
  intro a b h
  dsimp at h
  have hh : g a = g b := by
    rcases le_total a b with h'|h' <;> have := hg h' <;> have h'' := hf h' <;> omega
  exact and_congr (he a b hh) (hb a b (by omega))

variable {ι : Type} {S : Finset ι} {A : ι → ℝ → Prop} {k : ι → ℕ}
theorem combine (h : ∀ i ∈ S, Cuts (A i) (k i))
    (ho : ∀ a b, (∀ i ∈ S, A i a ↔ A i b) → (P a ↔ P b)) :
    Cuts P (∑ i ∈ S, k i) := by
  have ex : ∀ i, ∃ g : ℝ → ℕ, i ∈ S → Monotone g ∧ (∀ a, g a ≤ k i) ∧
      ∀ a b, g a = g b → (A i a ↔ A i b) := by
    intro i
    by_cases hi : i ∈ S
    · obtain ⟨g,hg⟩ := h i hi
      exact ⟨g,fun _ => hg⟩
    exact ⟨fun _ => 0,fun hh => (hi hh).elim⟩
  choose g hg using ex
  refine ⟨fun x => ∑ i ∈ S, g i x,fun a b hab => Finset.sum_le_sum fun i hi => (hg i hi).1 hab,
    fun a => Finset.sum_le_sum fun i hi => (hg i hi).2.1 a,?_⟩
  have eq (a b : ℝ) (hab : a ≤ b) (he : ∑ i ∈ S, g i a = ∑ i ∈ S, g i b) :
      P a ↔ P b := by
    refine ho a b fun i hi => (hg i hi).2.2 a b ?_
    by_contra hh
    exact he.not_lt (Finset.sum_lt_sum (fun j hj => (hg j hj).1 hab)
      ⟨i,hi,lt_of_le_of_ne ((hg i hi).1 hab) hh⟩)
  intro a b he
  exact (le_total a b).elim (fun h => eq a b h he) fun h => (eq b a h he.symm).symm

theorem all_on (h : ∀ i ∈ S, Cuts (A i) (k i)) :
    Cuts (fun x => ∀ i ∈ S, A i x) (∑ i ∈ S, k i) :=
  combine h fun _ _ he => forall_congr' fun i => forall_congr' fun hi => he i hi

end BPSW.MinorScore

#check @BPSW.MinorScore.mono
#check @BPSW.MinorScore.anti
#check @BPSW.MinorScore.weaken
#check @BPSW.MinorScore.change
#check @BPSW.MinorScore.both
#check @BPSW.MinorScore.combine
#check @BPSW.MinorScore.all_on
#print axioms BPSW.MinorScore.mono
#print axioms BPSW.MinorScore.anti
#print axioms BPSW.MinorScore.weaken
#print axioms BPSW.MinorScore.change
#print axioms BPSW.MinorScore.both
#print axioms BPSW.MinorScore.combine
#print axioms BPSW.MinorScore.all_on
