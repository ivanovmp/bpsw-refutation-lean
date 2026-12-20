import BPSW.ArcForm

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.SignalMatrix


open BPSW.ArcForm
open scoped ComplexConjugate

theorem schur {α : Type} (E : Finset α) (c : α → ℂ) (H : α → α → ℂ) {R : ℝ}
    (hs : ∀ i ∈ E, ∀ j ∈ E, ‖H i j‖ = ‖H j i‖)
    (hr : ∀ i ∈ E, (∑ j ∈ E, ‖H i j‖) ≤ R) :
    ‖quad E c H‖ ≤ R * ∑ i ∈ E, ‖c i‖^2 := by
  let W (i j : α) := ‖H i j‖ * ‖c i‖^2
  have hw : (∑ i ∈ E, ∑ j ∈ E, W i j) ≤ R * ∑ i ∈ E, ‖c i‖^2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    unfold W
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (hr i hi) (sq_nonneg _)
  have he (i : α) (hi : i ∈ E) (j : α) (hj : j ∈ E) :
      ‖c i * conj (c j) * H i j‖ ≤ (W i j + W j i)/2 := by
    unfold W
    rw [norm_mul,norm_mul,Complex.norm_conj,hs i hi j hj]
    linarith only [mul_nonneg (norm_nonneg (H j i)) (sq_nonneg (‖c i‖ - ‖c j‖))]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i hi =>
    (norm_sum_le _ _).trans (Finset.sum_le_sum (he i hi))).trans ?_)
  simp only [← Finset.sum_div,Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j => W j i)]
  linarith only [hw]

theorem energy {α β : Type} (E : Finset α) (K : Finset β) (c : α → ℂ) (F : α → β → ℂ) :
    (↑(∑ k ∈ K, ‖∑ i ∈ E, c i * F i k‖ ^ 2 : ℝ):ℂ) =
    quad E c (fun i j => ∑ k ∈ K, F i k * conj (F j k)) := by
  simp only [Complex.ofReal_sum,Complex.ofReal_pow,← Complex.mul_conj',map_sum,map_mul,
    quad,Finset.sum_mul,Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring

end BPSW.SignalMatrix

#check @BPSW.SignalMatrix.schur
#check @BPSW.SignalMatrix.energy
#print axioms BPSW.SignalMatrix.schur
#print axioms BPSW.SignalMatrix.energy
