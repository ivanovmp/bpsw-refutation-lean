import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Positivity
import BPSW.MasterSupport
import Mathlib.Tactic.Linarith

set_option Elab.async false
open scoped BigOperators Classical
namespace BPSW.OldExtension

variable {ι : Type*}

private theorem inter_bound (F : Finset (Finset ι)) (w : Finset ι → ℝ)
    (X : Finset ι) {c : ℝ} (h : ∀ i ∈ X, ∑ J ∈ F.filter (fun J => i ∈ J), w J ≤ c) :
    (∑ J ∈ F, w J * ((X ∩ J).card : ℝ)) ≤ X.card * c := by
  rw [MasterSupport.sum_weight_card_tags F X (fun J => X ∩ J) w
    (fun _ _ => Finset.inter_subset_left)]
  calc
    _ ≤ ∑ _i ∈ X, c := by
      refine Finset.sum_le_sum fun i hi => ?_
      simpa only [Finset.mem_inter, hi, true_and] using h i hi
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

/-- At least half the mass remains after excluding large sets and
sets meeting the earlier union X. -/
theorem disjoint_mass (S X : Finset ι) (F : Finset (Finset ι)) (w : Finset ι → ℝ)
    (hX : X ⊆ S) (hF : ∀ J ∈ F, J ⊆ S) (hw : ∀ J ∈ F, 0 ≤ w J)
    {D θ : ℝ} (hD : 0 < D) (hs : (S.card : ℝ) * θ ≤ D / 4)
    (hx : (X.card : ℝ) * θ ≤ 1 / 4)
    (hm : ∀ i ∈ S, (∑ J ∈ F.filter (fun J => i ∈ J), w J) ≤ θ * ∑ J ∈ F, w J) :
    (∑ J ∈ F, w J) / 2 ≤
      ∑ J ∈ F.filter (fun J => Disjoint X J ∧ (J.card : ℝ) ≤ D), w J := by
  let μ := ∑ J ∈ F, w J
  have hn : 0 ≤ μ := Finset.sum_nonneg hw
  have h₁ : ∑ J ∈ F, w J * (J.card : ℝ) ≤ D / 4 * μ := by
    have hh := inter_bound F w S hm
    rw [← mul_assoc] at hh
    refine le_trans (le_trans ?_ hh) (mul_le_mul_of_nonneg_right hs hn)
    refine Finset.sum_le_sum fun J hJ => ?_
    rw [Finset.inter_eq_right.mpr (hF J hJ)]
  have h₂ : (∑ J ∈ F, w J * ((X ∩ J).card : ℝ)) ≤ 1 / 4 * μ := by
    have hh := inter_bound F w X (fun i hi => hm i (hX hi))
    rw [← mul_assoc] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right hx hn)
  let good (J : Finset ι) := Disjoint X J ∧ (J.card : ℝ) ≤ D
  have hc : μ ≤ (∑ J ∈ F.filter good, w J) +
      (∑ J ∈ F, w J * ((X ∩ J).card : ℝ)) + (∑ J ∈ F, w J * (J.card : ℝ)) / D := by
    rw [Finset.sum_filter, Finset.sum_div, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun J hJ => ?_
    have hj := hw J hJ
    have hcard : 0 ≤ w J * (J.card : ℝ) / D := by positivity
    have hi : 0 ≤ w J * ((X ∩ J).card : ℝ) := by positivity
    split_ifs with h
    · exact le_add_of_le_of_nonneg (le_add_of_nonneg_right hi) hcard
    rw [zero_add]
    by_cases hd : Disjoint X J
    · have hJ' : D ≤ (J.card : ℝ) := le_of_not_ge (fun hle => h ⟨hd, hle⟩)
      exact le_add_of_nonneg_of_le hi ((le_div_iff₀ hD).mpr (mul_le_mul_of_nonneg_left hJ' hj))
    · have ha : 1 ≤ ((X ∩ J).card : ℝ) := by
        exact_mod_cast Finset.card_pos.mpr (Finset.not_disjoint_iff_nonempty_inter.mp hd)
      exact le_add_of_le_of_nonneg (le_mul_of_one_le_right hj ha) hcard
  have ht : (∑ J ∈ F, w J * (J.card : ℝ)) / D ≤ μ / 4 :=
    (div_le_iff₀ hD).mpr (h₁.trans_eq (by ring))
  change μ / 2 ≤ ∑ J ∈ F.filter good, w J
  linarith only [hc, h₂, ht]

end BPSW.OldExtension

#check @BPSW.OldExtension.disjoint_mass
#print axioms BPSW.OldExtension.disjoint_mass
