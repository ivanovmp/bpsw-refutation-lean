import BPSW.GramScalar

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.GramCauchy


variable {α : Type} {R : ℝ}

theorem sum (E : Finset α) (z : α → ℂ) (u v : α → ℝ)
    (hr : 0 ≤ R) (hu : ∀ i ∈ E, 0 ≤ u i) (hv : ∀ i ∈ E, 0 ≤ v i)
    (h : ∀ i ∈ E, ‖z i‖^2 ≤ R*u i*v i) :
    ‖∑ i ∈ E, z i‖^2 ≤ R*(∑ i ∈ E, u i)*(∑ i ∈ E, v i) := by
  let X (i : α) := Real.sqrt (R*u i)
  let Y (i : α) := Real.sqrt (v i)
  have he : ‖∑ i ∈ E, z i‖ ≤ ∑ i ∈ E, X i*Y i := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
    unfold X Y
    rw [← Real.sqrt_mul (mul_nonneg hr (hu i hi))]
    exact Real.le_sqrt_of_sq_le (h i hi)
  refine (pow_le_pow_left₀ (norm_nonneg _) he 2).trans
    ((Finset.sum_mul_sq_le_sq_mul_sq E X Y).trans_eq ?_)
  rw [Finset.mul_sum E u R]
  exact congrArg₂ (· * ·) (Finset.sum_congr rfl fun i hi =>
    Real.sq_sqrt (mul_nonneg hr (hu i hi))) (Finset.sum_congr rfl fun i hi =>
    Real.sq_sqrt (hv i hi))

theorem weighted (E : Finset α) (w : α → ℝ) (z : α → ℂ) (u v : α → ℝ)
    (hr : 0 ≤ R) (hw : ∀ i ∈ E, 0 ≤ w i)
    (hu : ∀ i ∈ E, 0 ≤ u i) (hv : ∀ i ∈ E, 0 ≤ v i)
    (h : ∀ i ∈ E, ‖z i‖^2 ≤ R*u i*v i) :
    ‖∑ i ∈ E, (w i:ℂ)*z i‖^2 ≤ R*(∑ i ∈ E, w i*u i)*(∑ i ∈ E, w i*v i) := by
  refine sum E _ (fun i => w i*u i) (fun i => w i*v i) hr
    (fun i hi => mul_nonneg (hw i hi) (hu i hi))
    (fun i hi => mul_nonneg (hw i hi) (hv i hi)) ?_
  intro i hi
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hw i hi),mul_pow]
  exact (mul_le_mul_of_nonneg_left (h i hi) (sq_nonneg _)).trans_eq (by ring)

end BPSW.GramCauchy

#check @BPSW.GramCauchy.sum
#check @BPSW.GramCauchy.weighted
#print axioms BPSW.GramCauchy.sum
#print axioms BPSW.GramCauchy.weighted
