import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Real.Basic

set_option Elab.async false
open scoped BigOperators

namespace BPSW.TagCauchy

theorem bound (J : Finset ℕ) (G U : ℕ → ℝ) {A C : ℝ} (hA : 0 ≤ A)
    (hG : ∀ l ∈ J, U l ≠ 0 → |G l| ≤ A) (hU : (∑ l ∈ J, (U l)^2) ≤ C) :
    (∑ l ∈ J, G l * U l)^2 ≤ (J.card : ℝ) * A^2 * C := by
  have hpoint (l : ℕ) (hl : l ∈ J) : (G l * U l)^2 ≤ A^2 * (U l)^2 := by
    by_cases hz : U l = 0
    · simp [hz]
    rw [mul_pow]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg (G l)) hA).mpr (hG l hl hz)
  calc
    _ ≤ (J.card : ℝ) * ∑ l ∈ J, (G l * U l)^2 := by
      simpa using Finset.sum_mul_sq_le_sq_mul_sq J (fun _ => (1 : ℝ)) (fun l => G l * U l)
    _ ≤ (J.card : ℝ) * ∑ l ∈ J, A^2 * (U l)^2 :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpoint) (Nat.cast_nonneg _)
    _ = (J.card : ℝ) * A^2 * ∑ l ∈ J, (U l)^2 := by rw [← Finset.mul_sum, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left hU (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))

end BPSW.TagCauchy

#check @BPSW.TagCauchy.bound
#print axioms BPSW.TagCauchy.bound
