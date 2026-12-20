import BPSW.MinorAxis
import Mathlib.Tactic.Ring

set_option Elab.async false

open scoped Classical

namespace BPSW.MinorStrip

open MinorAxis (mid)
open MinorHull (node)

private theorem distance {R i j : ℕ} (hR : 0 < R) {a c : ℝ} (ha : 1/2 ≤ a)
    (hi : |mid R i*a-c| ≤ 1/(R:ℝ))
    (hj : |mid R j*a-c| ≤ 1/(R:ℝ)) :
    |(i:ℝ)-j| ≤ 4 := by
  have hR' : 0 < (R:ℝ) := by exact_mod_cast hR
  have ha₀ : 0 ≤ a := by linarith only [ha]
  have he : mid R i*a-mid R j*a = ((i:ℝ)-j)*a/(R:ℝ) := by
    simp only [mid, node]
    ring
  have hd := (abs_sub (mid R i*a-c) (mid R j*a-c)).trans (add_le_add hi hj)
  rw [sub_sub_sub_cancel_right, he, abs_div, abs_mul, abs_of_pos hR', abs_of_nonneg ha₀] at hd
  have hprod : |(i:ℝ)-j| * a ≤ 2 := calc
    _ ≤ (1/(R:ℝ)+1/(R:ℝ))*R := (div_le_iff₀ hR').mp hd
    _ = _ := by rw [add_mul, div_mul_cancel₀ _ hR'.ne']; norm_num
  have ha' := mul_le_mul_of_nonneg_left ha (abs_nonneg ((i:ℝ)-j))
  linarith only [hprod, ha']

/-- A strip of radius one mesh step meets at most six of the long midpoints
when the affine slope is at least one half. -/
theorem count (R : ℕ) (hR : 0 < R) (a c : ℝ) (ha : 1/2 ≤ a) :
    ((Finset.Ico R (16*R)).filter (fun i : ℕ => |mid R i*a-c| ≤ 1/(R:ℝ))).card ≤ 6 := by
  let S := (Finset.Ico R (16*R)).filter (fun i : ℕ => |mid R i*a-c| ≤ 1/(R:ℝ))
  change S.card ≤ 6
  by_cases hS : S.Nonempty
  · let j := S.min' hS
    have hj := (Finset.mem_filter.mp (Finset.min'_mem S hS)).2
    have hsub : S ⊆ Finset.Icc j (j+4) := by
      intro i hi
      have hd := distance hR ha (Finset.mem_filter.mp hi).2 hj
      have hi' : (i:ℝ) ≤ (j:ℝ)+4 := by linarith only [(abs_le.mp hd).2]
      exact Finset.mem_Icc.mpr ⟨Finset.min'_le S i hi, by exact_mod_cast hi'⟩
    apply (Finset.card_le_card hsub).trans
    rw [Nat.card_Icc]
    omega
  · simp [Finset.not_nonempty_iff_eq_empty.mp hS]

/-- A shift of size at most e can change an upper comparison only inside
the closed strip of radius e about its threshold. -/
theorem le_change {y c δ e : ℝ} (hδ : |δ| ≤ e) (h : ¬ (y ≤ c ↔ y-δ ≤ c)) :
    |y-c| ≤ e := by
  have he := (abs_nonneg δ).trans hδ
  obtain ⟨hδl, hδr⟩ := abs_le.mp hδ
  by_cases h₁ : y ≤ c
  · by_cases h₂ : y-δ ≤ c
    · exact False.elim (h (iff_of_true h₁ h₂))
    · exact abs_le.mpr ⟨by linarith only [not_le.mp h₂, hδl],
        by linarith only [h₁, he]⟩
  · by_cases h₂ : y-δ ≤ c
    · exact abs_le.mpr ⟨by linarith only [not_le.mp h₁, he],
        by linarith only [h₂, hδr]⟩
    · exact False.elim (h (iff_of_false h₁ h₂))

theorem lt_change {y c δ e : ℝ} (hδ : |δ| ≤ e) (h : ¬ (c < y ↔ c < y-δ)) :
    |y-c| ≤ e := by
  apply le_change hδ
  intro he
  apply h
  simpa only [not_le] using not_congr he

theorem ge_change {y c δ e : ℝ} (hδ : |δ| ≤ e) (h : ¬ (c ≤ y ↔ c ≤ y-δ)) :
    |y-c| ≤ e := by
  have hneg : |-δ| ≤ e := by simpa only [abs_neg] using hδ
  have hh : ¬ (c ≤ y ↔ c - -δ ≤ y) := by
    intro he
    apply h
    exact he.trans ⟨fun h' => by linarith only [h'], fun h' => by linarith only [h']⟩
  simpa only [abs_sub_comm c y] using le_change hneg hh

end BPSW.MinorStrip

#check @BPSW.MinorStrip.count
#check @BPSW.MinorStrip.le_change
#check @BPSW.MinorStrip.lt_change
#check @BPSW.MinorStrip.ge_change
#print axioms BPSW.MinorStrip.count
#print axioms BPSW.MinorStrip.le_change
#print axioms BPSW.MinorStrip.lt_change
#print axioms BPSW.MinorStrip.ge_change
