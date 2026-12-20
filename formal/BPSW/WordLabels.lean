import BPSW.TestPure

set_option Elab.async false

open scoped Classical
open BPSW.TestSpectrum

namespace BPSW.WordLabels

variable {β : Type*} {M : Finset β}

/-- Recover the primes whose labels occur in a draw. -/
noncomputable def high (l : Labels M) (a : Finset β) : Finset ℕ :=
  l.S.filter (fun p => l.tag p ∈ a)

@[simp]
theorem mem_high (l : Labels M) {a : Finset β} {p : ℕ} :
    p ∈ high l a ↔ p ∈ l.S ∧ l.tag p ∈ a :=
  Finset.mem_filter

theorem high_subset (l : Labels M) (a : Finset β) : high l a ⊆ l.S :=
  Finset.filter_subset _ _

theorem high_mono (l : Labels M) : Monotone (high l) := by
  intro a b hab p hp
  obtain ⟨hS, ha⟩ := (mem_high l).mp hp
  exact (mem_high l).mpr ⟨hS, hab ha⟩

theorem high_union (l : Labels M) (a b : Finset β) :
    high l (a ∪ b) = high l a ∪ high l b := by
  ext p
  simp only [mem_high, Finset.mem_union]
  tauto

theorem high_inter (l : Labels M) (a b : Finset β) :
    high l (a ∩ b) = high l a ∩ high l b := by
  ext p
  simp only [mem_high, Finset.mem_inter]
  tauto

/-- The selected prime labels form precisely the part of the draw in the
image of the label map. -/
theorem image_high (l : Labels M) (a : Finset β) :
    (high l a).image l.tag = a ∩ l.S.image l.tag := by
  ext i
  constructor
  · intro hi
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨hS, ha⟩ := (mem_high l).mp hp
    exact Finset.mem_inter.mpr ⟨ha, Finset.mem_image_of_mem l.tag hS⟩
  · intro hi
    obtain ⟨ha, hi'⟩ := Finset.mem_inter.mp hi
    obtain ⟨p, hS, rfl⟩ := Finset.mem_image.mp hi'
    exact Finset.mem_image_of_mem l.tag ((mem_high l).mpr ⟨hS, ha⟩)

theorem card_high (l : Labels M) (a : Finset β) :
    (high l a).card = (a ∩ l.S.image l.tag).card := by
  rw [← image_high, Finset.card_image_of_injective _ l.left.injective]

theorem card_high_inter (l : Labels M) (a b : Finset β) :
    (high l a ∩ high l b).card = ((a ∩ l.S.image l.tag) ∩ b).card := by
  rw [← high_inter, card_high]
  congr 1
  ext i
  simp only [Finset.mem_inter]
  tauto

theorem card_high_le (l : Labels M) (a : Finset β) :
    (high l a).card ≤ a.card := by
  rw [card_high]
  exact Finset.card_le_card Finset.inter_subset_left

end BPSW.WordLabels

#check @BPSW.WordLabels.mem_high
#check @BPSW.WordLabels.high_subset
#check @BPSW.WordLabels.high_mono
#check @BPSW.WordLabels.high_union
#check @BPSW.WordLabels.high_inter
#check @BPSW.WordLabels.image_high
#check @BPSW.WordLabels.card_high
#check @BPSW.WordLabels.card_high_inter
#check @BPSW.WordLabels.card_high_le
#print axioms BPSW.WordLabels.mem_high
#print axioms BPSW.WordLabels.high_subset
#print axioms BPSW.WordLabels.high_mono
#print axioms BPSW.WordLabels.high_union
#print axioms BPSW.WordLabels.high_inter
#print axioms BPSW.WordLabels.image_high
#print axioms BPSW.WordLabels.card_high
#print axioms BPSW.WordLabels.card_high_inter
#print axioms BPSW.WordLabels.card_high_le
