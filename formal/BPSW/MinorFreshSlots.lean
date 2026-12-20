import BPSW.MinorFreshSlotsCore
import BPSW.MinorLabel

set_option Elab.async false

open scoped BigOperators Classical

namespace BPSW.MinorFreshSlots

open MinorInitialSupport (slots)
open MinorFreshSlotsCore (fresh)
open MinorLabel (Arrow source target arrows)
open MinorLine (Vec)
open TagChoice (Tags product)
open BandFamily (Family)
open PairTags (tags)

variable {I : Finset ℕ} {P : ℕ → Finset ℕ} {m J b Y i y : ℕ}
variable {r : ℕ → Tags I P} {C : Finset Vec} {e : Arrow I P m}

theorem card_le (r : ℕ → Tags I P) (e : Arrow I P m) :
    (slots (target r e).1 \ slots (source r e).1).card ≤ I.card :=
  (Finset.card_le_card (MinorFreshSlotsCore.sdiff_subset e.1.2.1.1 e.1.2.1.2
    (r e.1.1.1) (r e.1.1.2))).trans (MinorFreshSlotsCore.fresh_card_le _)

private theorem arrow_data (he : e ∈ arrows r (tags I P y) Y i C) :
    e.1.1.1 ∈ tags I P y ∧ e.1.1.2 ∈ tags I P y ∧ e.1.1.1.Coprime e.1.1.2 ∧
      MinorPad.accept (r e.1.1.1) (r e.1.1.2) e.1.2.1 := by
  obtain ⟨hmem, hshape⟩ := Finset.mem_filter.mp he
  have hgood := (Finset.mem_product.mp (Finset.mem_product.mp hmem).1).1
  obtain ⟨hpair, hc⟩ := Finset.mem_filter.mp hgood
  obtain ⟨ha, hb⟩ := Finset.mem_product.mp hpair
  exact ⟨ha, hb, hc, hshape.2.1⟩

theorem differences (hf : Family J b I P) (hg : 1 ≤ BandGrid.g J b)
    (hr : ∀ a ∈ tags I P y, product (r a) = a) (he : e ∈ arrows r (tags I P y) Y i C) :
    slots (target r e).1 \ slots (source r e).1 = fresh (r e.1.1.1) ∧
      slots (source r e).1 \ slots (target r e).1 = fresh (r e.1.1.2) := by
  obtain ⟨ha, hb, hc, hacc⟩ := arrow_data he
  have hcop : (product (r e.1.1.1)).Coprime (product (r e.1.1.2)) := by rw [hr _ ha, hr _ hb]; exact hc
  obtain ⟨_, hnew₁, hnew₂⟩ := hacc
  exact ⟨MinorFreshSlotsCore.sdiff hf hg _ _ _ _ hcop hnew₁,
    MinorFreshSlotsCore.sdiff hf hg _ _ _ _ hcop.symm hnew₂⟩

private theorem tag_ge (hf : Family J b I P) {a : ℕ} (ha : a ∈ tags I P y) : 2^y ≤ a := by
  obtain ⟨f, hmem, rfl⟩ := Finset.mem_image.mp ha
  have hpos : 0 < product f := Finset.prod_pos fun i _ => (MinorTag.is_prime hf f i).pos
  rw [← (Finset.mem_filter.mp hmem).2]
  exact Nat.pow_log_le_self _ hpos.ne'

theorem weights (hf : Family J b I P) (hg : 1 ≤ BandGrid.g J b)
    (hr : ∀ a ∈ tags I P y, product (r a) = a) (he : e ∈ arrows r (tags I P y) Y i C) :
    (∏ p ∈ slots (target r e).1 \ slots (source r e).1, 1/((p:ℝ)+1)) ≤
        1/(↑(2^y:ℕ):ℝ) ∧
      (∏ p ∈ slots (source r e).1 \ slots (target r e).1, 1/((p:ℝ)+1)) ≤
        1/(↑(2^y:ℕ):ℝ) := by
  obtain ⟨ha, hb, _⟩ := arrow_data he
  obtain ⟨h₁, h₂⟩ := differences hf hg hr he
  have htag (a : ℕ) (ha' : a ∈ tags I P y) :
      (∏ p ∈ fresh (r a), 1/((p:ℝ)+1)) ≤ 1/(↑(2^y:ℕ):ℝ) := by
    refine (MinorFreshSlotsCore.weight hf hg _).trans ?_
    rw [hr _ ha']
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast tag_ge hf ha')
  rw [h₁, h₂]
  exact ⟨htag _ ha, htag _ hb⟩

end BPSW.MinorFreshSlots

#check @BPSW.MinorFreshSlots.card_le
#check @BPSW.MinorFreshSlots.differences
#check @BPSW.MinorFreshSlots.weights
#print axioms BPSW.MinorFreshSlots.card_le
#print axioms BPSW.MinorFreshSlots.differences
#print axioms BPSW.MinorFreshSlots.weights
