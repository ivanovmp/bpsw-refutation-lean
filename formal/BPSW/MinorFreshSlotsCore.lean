import BPSW.MinorInitialSupport

set_option Elab.async false

open scoped BigOperators Classical

namespace BPSW.MinorFreshSlotsCore

open MinorArray (Arr Pick)
open MinorInitialSupport (slots slot)
open TagChoice (Tags product)
open BandFamily (Family)

variable {I : Finset ℕ} {P : ℕ → Finset ℕ} {m J b : ℕ}

def fresh (f : Tags I P) : Finset ℕ := Finset.univ.image fun i : ↥I => (f i).val

private theorem mem_slots {X : Arr I P m} {p : ℕ} :
    p ∈ slots X ↔ ∃ (j : Fin m) (i : ↥I), p = (X j i).val := by
  constructor
  · intro hp
    obtain ⟨⟨j, i⟩, _, h⟩ := Finset.mem_image.mp hp
    exact ⟨j, i, h.symm⟩
  · rintro ⟨j, i, rfl⟩
    exact Finset.mem_image_of_mem (slot X) (Finset.mem_univ (j,i))

theorem mem_fresh {f : Tags I P} {p : ℕ} :
    p ∈ fresh f ↔ ∃ i : ↥I, p = (f i).val := by
  simp only [fresh, Finset.mem_image, Finset.mem_univ, true_and, eq_comm]

theorem fill (q : Pick I (m+1)) (X : Arr I P m) (f : Tags I P) :
    slots (MinorArray.fill q X f) = slots X ∪ fresh f := by
  ext p
  simp only [Finset.mem_union, mem_slots, mem_fresh]
  constructor
  · rintro ⟨j, i, h⟩
    by_cases he : j = q i
    · subst j
      rw [MinorArray.fill_apply_same] at h
      exact Or.inr ⟨i, h⟩
    · obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq he
      rw [← hk, MinorArray.fill_apply_succAbove] at h
      exact Or.inl ⟨k, i, h⟩
  · rintro (⟨j, i, h⟩ | ⟨i, h⟩)
    · refine ⟨(q i).succAbove j, i, ?_⟩
      rwa [MinorArray.fill_apply_succAbove]
    · refine ⟨q i, i, ?_⟩
      rwa [MinorArray.fill_apply_same]

theorem fresh_card_le (f : Tags I P) : (fresh f).card ≤ I.card := by
  exact Finset.card_image_le.trans_eq (by simp)

theorem sdiff_subset (q : Pick I (m+1)) (X : Arr I P m) (f g : Tags I P) :
    slots (MinorArray.fill q X f) \ slots (MinorArray.fill q X g) ⊆ fresh f := by
  rw [fill, fill]
  intro p hp
  obtain ⟨h₁, h₂⟩ := Finset.mem_sdiff.mp hp
  exact (Finset.mem_union.mp h₁).resolve_left (fun h => h₂ (Finset.mem_union_left _ h))

private theorem same_band (hf : Family J b I P) (hg : 1 ≤ BandGrid.g J b)
    (f g : Tags I P) {i j : ↥I} (he : (f i).val = (g j).val) : i = j := by
  apply Subtype.ext
  by_contra hne
  exact Finset.disjoint_left.mp (BandFamily.disjoint hf hg i.property j.property hne)
    (f i).property (he.symm ▸ (g j).property)

theorem sdiff (hf : Family J b I P) (hg : 1 ≤ BandGrid.g J b)
    (q : Pick I (m+1)) (X : Arr I P m) (f g : Tags I P)
    (hc : (product f).Coprime (product g)) (hn : ∀ i j, X j i ≠ f i) :
    slots (MinorArray.fill q X f) \ slots (MinorArray.fill q X g) = fresh f := by
  refine Finset.Subset.antisymm (sdiff_subset q X f g) ?_
  rw [fill, fill]
  intro p hp
  refine Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ hp, ?_⟩
  obtain ⟨i, hpi⟩ := mem_fresh.mp hp
  intro hp'
  rcases Finset.mem_union.mp hp' with hX | hg'
  · obtain ⟨j, k, hpk⟩ := mem_slots.mp hX
    have he := hpk.symm.trans hpi
    have hl := same_band hf hg (X j) f he
    subst k
    exact hn i j (Subtype.ext he)
  · obtain ⟨k, hpk⟩ := mem_fresh.mp hg'
    have he := hpi.symm.trans hpk
    have hl := same_band hf hg f g he
    subst k
    exact (MinorTag.coprime_iff hf hg f g).mp hc i (Subtype.ext he)

theorem fresh_prod (hf : Family J b I P) (hg : 1 ≤ BandGrid.g J b) (f : Tags I P) :
    (∏ p ∈ fresh f, p) = product f := by
  change (∏ p ∈ Finset.univ.image (fun i : ↥I => (f i).val), p) = ∏ i : ↥I, (f i).val
  rw [Finset.prod_image (fun _ _ _ _ h => same_band hf hg f f h)]

theorem weight (hf : Family J b I P) (hg : 1 ≤ BandGrid.g J b) (f : Tags I P) :
    (∏ p ∈ fresh f, 1/((p:ℝ)+1)) ≤ 1/(product f:ℝ) := by
  calc
    _ ≤ ∏ p ∈ fresh f, 1/(p:ℝ) := by
      refine Finset.prod_le_prod (fun p _ => div_nonneg zero_le_one (by positivity)) ?_
      intro p hp
      obtain ⟨i, rfl⟩ := mem_fresh.mp hp
      exact one_div_le_one_div_of_le (by exact_mod_cast (MinorTag.is_prime hf f i).pos)
        (le_add_of_nonneg_right zero_le_one)
    _ = _ := by
      rw [Finset.prod_div_distrib, Finset.prod_const_one, ← Nat.cast_prod, fresh_prod hf hg f]

end BPSW.MinorFreshSlotsCore

#check @BPSW.MinorFreshSlotsCore.mem_fresh
#check @BPSW.MinorFreshSlotsCore.fill
#check @BPSW.MinorFreshSlotsCore.fresh_card_le
#check @BPSW.MinorFreshSlotsCore.sdiff_subset
#check @BPSW.MinorFreshSlotsCore.sdiff
#check @BPSW.MinorFreshSlotsCore.fresh_prod
#check @BPSW.MinorFreshSlotsCore.weight
#print axioms BPSW.MinorFreshSlotsCore.mem_fresh
#print axioms BPSW.MinorFreshSlotsCore.fill
#print axioms BPSW.MinorFreshSlotsCore.fresh_card_le
#print axioms BPSW.MinorFreshSlotsCore.sdiff_subset
#print axioms BPSW.MinorFreshSlotsCore.sdiff
#print axioms BPSW.MinorFreshSlotsCore.fresh_prod
#print axioms BPSW.MinorFreshSlotsCore.weight
