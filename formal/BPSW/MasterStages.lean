import BPSW.MasterExtraction
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin

set_option Elab.async false
open scoped BigOperators Classical
namespace BPSW.MasterStages

open MasterExtraction

variable {α β γ : Type*} (high full : α → Finset β) (tag : α → γ)

/-- One available stage after previously recorded positions have been
excluded. All witnesses of the stage use the same auxiliary tuple. -/
def Available (valid : α → Prop) (B D m r : ℕ) (X : Finset β) : Prop :=
  ∃ (A : Finset α) (t : γ),
    (∀ a ∈ A, valid a ∧ tag a = t ∧ high a ⊆ full a ∧ (full a).card ≤ D ∧
      ∀ p ∈ X, p ∉ full a) ∧ Set.InjOn high ↑A ∧ B ^ r * m ≤ (B - D) ^ r * A.card

/-- Concatenating stages costs one auxiliary tuple per stage.
Each new stage is chosen only after seeing the earlier pivot positions. -/
theorem exists_stages (valid : α → Prop) {B D m r s : ℕ}
    (hB : 0 < B) (hD : D ≤ B)
    (hbin : (∑ j ∈ Finset.range (D + 1), B.choose j) < m)
    (hpool : ∀ X : Finset β, X.card < r * s → Available high full tag valid B D m r X) :
    ∃ (a : Fin (r * s) → α) (p : Fin (r * s) → β) (tags : Finset γ),
      tags.card ≤ s ∧ (∀ i, valid (a i) ∧ tag (a i) ∈ tags ∧ p i ∈ high (a i)) ∧
      ∀ i j, i < j → p i ∉ full (a j) := by
  by_cases hr : r = 0
  · subst r
    rw [Nat.zero_mul]
    exact ⟨Fin.elim0, Fin.elim0, ∅, Nat.zero_le _, fun i => i.elim0, fun i => i.elim0⟩
  induction s with
  | zero =>
    exact ⟨Fin.elim0, Fin.elim0, ∅, le_rfl, fun i => i.elim0, fun i => i.elim0⟩
  | succ s ih =>
    rw [Nat.mul_succ] at hpool ⊢
    obtain ⟨a, p, tags, htags, ha, hp⟩ :=
      ih (fun X hX => hpool X (Nat.lt_of_lt_of_le hX (Nat.le_add_right _ _)))
    let X := Finset.univ.image p
    have hX : X.card < r * s + r := by
      have hle : X.card ≤ r * s := by
        simpa [X] using (Finset.card_image_le (s := Finset.univ) (f := p))
      exact Nat.lt_of_le_of_lt hle (Nat.lt_add_of_pos_right (Nat.pos_of_ne_zero hr))
    obtain ⟨A, t, hA, hinj, hcount⟩ := hpool X hX
    have hsize (u : α) (hu : u ∈ A) := (hA u hu).2.2.2.1
    have hwide := wide_of_distinct high A hinj
      (fun u hu => (Finset.card_le_card (hA u hu).2.2.1).trans (hsize u hu)) hbin
    obtain ⟨b, q, hb, hq, hn⟩ := exists_triangular high full hB hD A hsize hwide r hcount
    refine ⟨Fin.append a b, Fin.append p q, insert t tags,
      (Finset.card_insert_le _ _).trans (Nat.succ_le_succ htags), ?_, ?_⟩
    · intro i
      cases i using Fin.addCases with
      | left i =>
        rw [Fin.append_left, Fin.append_left]
        exact ⟨(ha i).1, Finset.mem_insert_of_mem (ha i).2.1, (ha i).2.2⟩
      | right i =>
        rw [Fin.append_right, Fin.append_right]
        exact ⟨(hA _ (hb i)).1, Finset.mem_insert.mpr (.inl (hA _ (hb i)).2.1), hq i⟩
    · intro i j
      cases i using Fin.addCases with
      | left i =>
        cases j using Fin.addCases with
        | left j =>
          intro hij
          rw [Fin.append_left, Fin.append_left]
          exact hp i j hij
        | right j =>
          intro _
          rw [Fin.append_left, Fin.append_right]
          exact (hA _ (hb j)).2.2.2.2 _ (Finset.mem_image_of_mem p (Finset.mem_univ i))
      | right i =>
        cases j using Fin.addCases with
        | left j =>
          intro hij
          change r * s + i.val < j.val at hij
          omega
        | right j =>
          intro hij
          rw [Fin.append_right, Fin.append_right]
          exact hn i j (Nat.lt_of_add_lt_add_left (show r * s + i.val < r * s + j.val from hij))

end BPSW.MasterStages
#check @BPSW.MasterStages.exists_stages
#print axioms BPSW.MasterStages.exists_stages
