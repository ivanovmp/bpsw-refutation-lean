import BPSW.MarkModel

set_option Elab.async false
set_option maxHeartbeats 650000

open scoped BigOperators
open BPSW.PrimeModel BPSW.ShortPair

namespace BPSW.MarkHarmonic

noncomputable def mass (S : Finset ℕ) : ℝ :=
  ∑ p ∈ S, 1 / (p : ℝ)

private theorem factor_pos {r : ℝ} (hr : 1 < r) : 0 < 1 - 1 / r := by
  have hr0 : 0 < r := by linarith
  exact sub_pos.mpr ((div_lt_iff₀ hr0).mpr (by simpa only [one_mul] using hr))

private theorem log_factor {r : ℝ} (hr : 1 < r) :
    1 / r ≤ -Real.log (1 - 1 / r) ∧ -Real.log (1 - 1 / r) ≤ 1 / (r - 1) := by
  have hr0 : 0 < r := by linarith
  have hr1 : 0 < r - 1 := by linarith
  have hp := factor_pos hr
  have hl := Real.log_le_sub_one_of_pos hp
  have hu := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [Real.log_inv] at hu
  refine ⟨by linarith only [hl], hu.trans_eq ?_⟩
  have he : 1 - 1 / r = (r - 1) / r := by rw [sub_div, div_self hr0.ne']
  rw [he, inv_div]
  field_simp [hr1.ne']
  ring

private theorem scale {p c : ℝ} (hp : 5 ≤ p) (hc : c ≤ 2) :
    1 / (p - c) ≤ 2 / p := by
  apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
  linarith

theorem positive {S : Finset ℕ} (hS : ∀ p ∈ S, 5 ≤ p) :
    0 < model S inv ∧ 0 < MarkModel.E S := by
  have h (p : ℕ) (hp : p ∈ S) : (5:ℝ) ≤ p := by exact_mod_cast hS p hp
  unfold model inv MarkModel.E
  exact ⟨Finset.prod_pos (fun p hp => factor_pos (by linarith only [h p hp])),
    Finset.prod_pos (fun p hp => factor_pos (by linarith only [h p hp]))⟩

theorem bound {S : Finset ℕ} (hS : ∀ p ∈ S, 5 ≤ p) :
    mass S ≤ -Real.log (model S inv) ∧ -Real.log (model S inv) ≤ 2 * mass S := by
  have hp' (p : ℕ) (hp : p ∈ S) : (5:ℝ) ≤ p := by exact_mod_cast hS p hp
  have hnz (p : ℕ) (hp : p ∈ S) : 1 - 1 / (p : ℝ) ≠ 0 :=
    (factor_pos (by linarith only [hp' p hp])).ne'
  unfold model inv mass
  rw [Real.log_prod hnz, ← Finset.sum_neg_distrib, Finset.mul_sum]
  constructor
  · exact Finset.sum_le_sum fun p hp => (log_factor (r := (p : ℝ)) (by linarith only [hp' p hp])).1
  · refine Finset.sum_le_sum fun p hp => (log_factor (r := (p : ℝ)) (by linarith only [hp' p hp])).2.trans ?_
    simpa only [mul_one_div, mul_one] using scale (hp' p hp) (show (1:ℝ) ≤ 2 by norm_num)

theorem E_bound {S : Finset ℕ} (hS : ∀ p ∈ S, 5 ≤ p) :
    -Real.log (MarkModel.E S) ≤ 2 * mass S := by
  have hp' (p : ℕ) (hp : p ∈ S) : (5:ℝ) ≤ p := by exact_mod_cast hS p hp
  have hnz (p : ℕ) (hp : p ∈ S) : 1 - 1 / ((p : ℝ) - 1) ≠ 0 :=
    (factor_pos (by linarith only [hp' p hp])).ne'
  unfold MarkModel.E mass
  rw [Real.log_prod hnz, ← Finset.sum_neg_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun p hp => (log_factor (r := (p : ℝ) - 1) (by linarith only [hp' p hp])).2.trans ?_
  simpa only [sub_sub, one_add_one_eq_two, mul_one_div, mul_one] using
    scale (hp' p hp) (show (2:ℝ) ≤ 2 by exact le_rfl)

end BPSW.MarkHarmonic

#check @BPSW.MarkHarmonic.positive
#check @BPSW.MarkHarmonic.bound
#check @BPSW.MarkHarmonic.E_bound
#print axioms BPSW.MarkHarmonic.positive
#print axioms BPSW.MarkHarmonic.bound
#print axioms BPSW.MarkHarmonic.E_bound
