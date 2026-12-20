import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Group.Basic

set_option Elab.async false
set_option maxHeartbeats 650000

open scoped BigOperators

namespace BPSW.ArcCauchy

theorem single {α : Type*} (E : Finset α) (f : α → ℂ) :
    ‖∑ x ∈ E, f x‖^2 ≤ (E.card:ℝ) * ∑ x ∈ E, ‖f x‖^2 := by
  calc
    _ ≤ (∑ x ∈ E, ‖f x‖)^2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le E f) 2
    _ ≤ _ := by
      simpa using Finset.sum_mul_sq_le_sq_mul_sq E (fun _ => (1:ℝ)) (fun x => ‖f x‖)

theorem bound {α β : Type*} (E : Finset α) (K : Finset β) (F : α → β → ℂ)
    {C : ℝ} (h : ∀ x ∈ E, (∑ k ∈ K, ‖F x k‖^2) ≤ C) :
    (∑ k ∈ K, ‖∑ x ∈ E, F x k‖^2) ≤ (E.card:ℝ)^2 * C := by
  calc
    _ ≤ ∑ k ∈ K, (E.card:ℝ) * ∑ x ∈ E, ‖F x k‖^2 :=
      Finset.sum_le_sum fun k _ => single E (fun x => F x k)
    _ = (E.card:ℝ) * ∑ x ∈ E, ∑ k ∈ K, ‖F x k‖^2 := by
      rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ (E.card:ℝ) * ∑ _x ∈ E, C :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum h) (Nat.cast_nonneg _)
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, pow_two, mul_assoc]

end BPSW.ArcCauchy

#check @BPSW.ArcCauchy.single
#check @BPSW.ArcCauchy.bound
#print axioms BPSW.ArcCauchy.single
#print axioms BPSW.ArcCauchy.bound