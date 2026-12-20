import BPSW.MinorMenu

set_option Elab.async false

open scoped BigOperators Classical

namespace BPSW.MinorTagSplit

open TagChoice (Tags product)
open MinorMenu (high)
open MinorTrial (low lowerSet)
open PairTags (tags)

variable {I : Finset ℕ} {P : ℕ → Finset ℕ}

theorem product_split (f : Tags I P) (i : ↥I) :
    product f = (f i).val * high i f * low i f := by
  let S := (Finset.univ : Finset ↥I).erase i
  have hh : S.filter (fun j => i.val < j.val) =
      (Finset.univ : Finset ↥I).filter (fun j => i.val < j.val) := by
    ext j
    simp only [S, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
    exact ⟨fun hj => hj.2, fun hj => ⟨fun he => hj.ne (congrArg Subtype.val he.symm), hj⟩⟩
  have hl : S.filter (fun j => ¬ i.val < j.val) =
      (Finset.univ : Finset ↥I).filter (fun j => j.val < i.val) := by
    ext j
    simp only [S, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
    constructor
    · rintro ⟨hne, hnot⟩
      have hne' : j.val ≠ i.val := fun he => hne (Subtype.ext he)
      omega
    · intro hj
      exact ⟨fun he => hj.ne (congrArg Subtype.val he), not_lt_of_ge hj.le⟩
  calc
    _ = (f i).val * (∏ j ∈ S, (f j).val) :=
      (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm
    _ = (f i).val * (high i f * low i f) := by
      rw [← Finset.prod_filter_mul_prod_filter_not S (fun j => i.val < j.val)
        (fun j => (f j).val), hh, hl, high, low]
    _ = _ := (mul_assoc _ _ _).symm

theorem high_eq (i : ↥I) (f g : Tags I P) (h : ∀ j : ↥I, i < j → f j = g j) :
    high i f = high i g := by
  exact Finset.prod_congr rfl fun j hj =>
    congrArg Subtype.val (h j (Finset.mem_filter.mp hj).2)

theorem tag_eq {y a p : ℕ} (r : ℕ → Tags I P) (i : ↥I) (f : Tags I P)
    (hr : ∀ b ∈ tags I P y, product (r b) = b)
    (ha : a ∈ tags I P y) (hp : (r a i).val = p)
    (hf : ∀ j : ↥I, i < j → r a j = f j) :
    a = p * high i f * low i (r a) := calc
    _ = product (r a) := (hr a ha).symm
    _ = _ := by rw [product_split (r a) i, hp, high_eq i (r a) f hf]

/-- With the entry at the split and all later entries fixed, each
admissible numerical tag is determined by its lower product. -/
theorem card_le {y : ℕ} (r : ℕ → Tags I P) (i : ↥I) (p : ℕ) (f : Tags I P)
    (hr : ∀ a ∈ tags I P y, product (r a) = a) :
    ((tags I P y).filter (fun a => (r a i).val = p ∧
      ∀ j : ↥I, i < j → r a j = f j)).card ≤ (lowerSet I P i).card := by
  refine Finset.card_le_card_of_injOn (fun a => low i (r a)) ?_ ?_
  · intro a _
    exact Finset.mem_image_of_mem _ (Finset.mem_univ (r a))
  · intro a ha b hb h
    obtain ⟨ha, hpa, hfa⟩ := Finset.mem_filter.mp ha
    obtain ⟨hb, hpb, hfb⟩ := Finset.mem_filter.mp hb
    calc
      a = p * high i f * low i (r a) := tag_eq r i f hr ha hpa hfa
      _ = p * high i f * low i (r b) := congrArg (fun n => p * high i f * n) h
      _ = b := (tag_eq r i f hr hb hpb hfb).symm

end BPSW.MinorTagSplit

#check @BPSW.MinorTagSplit.product_split
#print axioms BPSW.MinorTagSplit.product_split
#check @BPSW.MinorTagSplit.high_eq
#print axioms BPSW.MinorTagSplit.high_eq
#check @BPSW.MinorTagSplit.tag_eq
#print axioms BPSW.MinorTagSplit.tag_eq
#check @BPSW.MinorTagSplit.card_le
#print axioms BPSW.MinorTagSplit.card_le
