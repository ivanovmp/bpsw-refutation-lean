import BPSW.SignalMatrix
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

set_option Elab.async false

open scoped BigOperators ComplexConjugate

namespace BPSW.GramScalar

/-- A Gram row bound over an expanded column set controls the bilinear form
on the original rows and columns. -/
theorem bound {α : Type} (S T : Finset α) (hs : S ⊆ T) (K : α → α → ℂ) {R : ℝ}
    (hr : ∀ x ∈ S, (∑ y ∈ S, ‖∑ z ∈ T, K x z * conj (K y z)‖) ≤ R)
    (u v : α → ℂ) :
    ‖∑ x ∈ S, ∑ y ∈ S, conj (u x)*K x y*v y‖^2 ≤
      R*(∑ x ∈ S, ‖u x‖^2)*(∑ y ∈ S, ‖v y‖^2) := by
  let W (y : α) := ∑ x ∈ S, conj (u x)*K x y
  let H (x y : α) := ∑ z ∈ T, K x z * conj (K y z)
  have hsym (x y : α) : ‖H x y‖ = ‖H y x‖ := by
    have hconj : H x y = conj (H y x) := by
      simp only [H, map_sum, map_mul, Complex.conj_conj]
      exact Finset.sum_congr rfl fun z _ => mul_comm _ _
    rw [hconj, Complex.norm_conj]
  have hE : (∑ y ∈ T, ‖W y‖^2) ≤ R*(∑ x ∈ S, ‖u x‖^2) := by
    have hnonneg : 0 ≤ ∑ y ∈ T, ‖W y‖^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    calc
      _ = ‖ArcForm.quad S (fun x => conj (u x)) H‖ := by
        rw [← SignalMatrix.energy S T (fun x => conj (u x)) K]
        change _ = ‖((∑ y ∈ T, ‖W y‖^2 : ℝ):ℂ)‖
        rw [Complex.norm_real, Real.norm_of_nonneg hnonneg]
      _ ≤ _ := by
        simpa only [Complex.norm_conj] using
          SignalMatrix.schur S (fun x => conj (u x)) H (fun x _ y _ => hsym x y) hr
  have hsum : (∑ x ∈ S, ∑ y ∈ S, conj (u x)*K x y*v y) = ∑ y ∈ S, W y*v y := by
    simp only [W, Finset.sum_mul]
    exact Finset.sum_comm
  rw [hsum]
  calc
    _ ≤ (∑ y ∈ S, ‖W y‖*‖v y‖)^2 := by
      apply pow_le_pow_left₀ (norm_nonneg _) _ 2
      simpa only [norm_mul] using norm_sum_le S (fun y => W y*v y)
    _ ≤ (∑ y ∈ S, ‖W y‖^2)*(∑ y ∈ S, ‖v y‖^2) :=
      Finset.sum_mul_sq_le_sq_mul_sq S (fun y => ‖W y‖) (fun y => ‖v y‖)
    _ ≤ _ := mul_le_mul_of_nonneg_right
      ((Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => sq_nonneg _)).trans hE)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)

end BPSW.GramScalar

#check @BPSW.GramScalar.bound
#print axioms BPSW.GramScalar.bound
