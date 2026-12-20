import BPSW.TagCauchy
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Positivity

set_option Elab.async false
open scoped BigOperators

namespace BPSW.TagPrice

theorem bound {N Y b : ℕ} (G U : ℕ → ℝ) {A : ℝ} (hb : 0 < b) (hY : 0 < Y) (hA : 0 ≤ A)
    (hG : ∀ l ∈ Finset.Icc 1 (2*N/Y), U l ≠ 0 → |G l| ≤ A)
    (hU : (∑ l ∈ Finset.Icc 1 (2*N/Y), (U l)^2) ≤ (N:ℝ)*Y/(b:ℝ)^10) :
    |∑ l ∈ Finset.Icc 1 (2*N/Y), G l*U l| ≤ 2*(N:ℝ)*A/(b:ℝ)^5 := by
  let J := Finset.Icc 1 (2*N/Y)
  have hc : J.card = 2*N/Y := by simp only [J, Nat.card_Icc, Nat.add_sub_cancel]
  have hc' : (J.card : ℝ) * (Y : ℝ) ≤ 2 * (N : ℝ) := by
    exact_mod_cast ((Nat.le_div_iff_mul_le hY).mp hc.le)
  have hb' : (0:ℝ) < b := Nat.cast_pos.mpr hb
  have hC := TagCauchy.bound J G U hA hG hU
  have hR : 0 ≤ 2*(N:ℝ)*A/(b:ℝ)^5 := by positivity
  apply (sq_le_sq₀ (abs_nonneg _) hR).mp
  rw [sq_abs]
  calc
    _ ≤ (J.card:ℝ) * A^2 * ((N:ℝ)*Y/(b:ℝ)^10) := hC
    _ = ((J.card:ℝ) * (Y:ℝ)) * ((N:ℝ)*A^2/(b:ℝ)^10) := by ring
    _ ≤ (2 * (N:ℝ)) * ((N:ℝ)*A^2/(b:ℝ)^10) :=
      mul_le_mul_of_nonneg_right hc' (by positivity)
    _ = 2 * (((N:ℝ)*A/(b:ℝ)^5)^2) := by
      rw [div_pow, ← pow_mul, show 5*2 = 10 by decide]
      ring
    _ ≤ 4 * (((N:ℝ)*A/(b:ℝ)^5)^2) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (show (2:ℕ) ≤ 4 by decide) : (2:ℝ) ≤ 4) (sq_nonneg _)
    _ = _ := by ring

end BPSW.TagPrice

#check @BPSW.TagPrice.bound
#print axioms BPSW.TagPrice.bound
