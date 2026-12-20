import BPSW.GramStrip
import BPSW.GramIntervals

set_option Elab.async false

open scoped Classical

namespace BPSW.GramLayerSize

open GramStrip (Base Axis cols pt col idx)
open MinorLine (Vec)

variable {b : Base} {α : ℝ}

/-- On a single column, the short strip has width at most `1 / α`
in the integral coordinate along the chosen axis. -/
theorem keys (a : Axis b) (ha : 0 < α) (hu : α ≤ 1) (hw : α ≤ b.H a.W)
    (j : ℤ) (E : Finset ℤ) (hE : ∀ i ∈ E, pt a i j ∈ cols b) :
    (E.card:ℝ) ≤ 2/α := by
  have hf (i : ℤ) : b.H (pt a i j) = (i:ℝ)*b.H a.W+(j:ℝ)*b.H a.V :=
    b.linear a.W a.V i j
  have hdiam (i : ℤ) (hi : i ∈ E) (k : ℤ) (hk : k ∈ E) :
      |(i:ℝ)-k| ≤ 1/α := by
    obtain ⟨hi₁, hi₂⟩ := (GramStrip.mem.mp (hE i hi)).2.1
    obtain ⟨hk₁, hk₂⟩ := (GramStrip.mem.mp (hE k hk)).2.1
    have hshort : |b.H (pt a i j)-b.H (pt a k j)| ≤ 1 :=
      abs_le.mpr ⟨by linarith only [hi₁, hk₂], by linarith only [hi₂, hk₁]⟩
    have he : b.H (pt a i j)-b.H (pt a k j) = ((i:ℝ)-k)*b.H a.W := by
      rw [hf, hf]
      ring
    rw [he, abs_mul, abs_of_pos (ha.trans_le hw)] at hshort
    exact (le_div_iff₀ ha).mpr
      ((mul_le_mul_of_nonneg_left hw (abs_nonneg _)).trans hshort)
  calc
    _ ≤ 1/α+1 := GramIntervals.card_diameter E (div_nonneg zero_le_one ha.le) hdiam
    _ ≤ 2/α := by
      apply (le_div_iff₀ ha).mpr
      rw [add_mul, div_mul_cancel₀ _ ha.ne', one_mul]
      linarith only [hu]

theorem card (a : Axis b) (ha : 0 < α) (hu : α ≤ 1) (hw : α ≤ b.H a.W)
    (E : Finset Vec) (hE : E ⊆ cols b) (h : ∀ z ∈ E, ∀ w ∈ E, col a z = col a w) :
    (E.card:ℝ) ≤ 2/α := by
  by_cases he : E.Nonempty
  · obtain ⟨z₀, hz₀⟩ := he
    have hinj : Set.InjOn (idx a) E := fun z hz w hw' hi =>
      GramStrip.unique a (hE hz) (hE hw') hi (h z hz w hw')
    rw [← Finset.card_image_of_injOn hinj]
    apply keys a ha hu hw (col a z₀) (E.image (idx a))
    intro i hi
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hi
    rw [← h z hz z₀ hz₀, GramStrip.recover a (hE hz)]
    exact hE hz
  · rw [Finset.not_nonempty_iff_eq_empty.mp he, Finset.card_empty, Nat.cast_zero]
    exact div_nonneg zero_le_two ha.le

end BPSW.GramLayerSize

#check @BPSW.GramLayerSize.keys
#print axioms BPSW.GramLayerSize.keys
#check @BPSW.GramLayerSize.card
#print axioms BPSW.GramLayerSize.card
