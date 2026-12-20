import BPSW.MinorEnd

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.MinorAverage


open BPSW.MinorCount BPSW.MinorEnd
variable {ι : Type} [Fintype ι] {b : ℕ}

noncomputable def kept (μ : ι → ℝ) (accept : ι → Prop) (pass : ι → Pair → Prop)
    (p : Pair) : ℝ := ∑ i, if accept i ∧ pass i p then μ i else 0

theorem loss {μ : ι → ℝ} {accept : ι → Prop} {pass : ι → Pair → Prop}
    {E : Finset Pair} {C : ℝ} (hb : 2 ≤ b) (hC : (E.card:ℝ) ≤ C)
    (hμ : ∀ i, 0 ≤ μ i) (h1 : ∑ i, μ i = 1)
    (hbad : (∑ i, if accept i then 0 else μ i) ≤ 1/(b:ℝ)^218)
    (hend : ∀ i, accept i → (∑ p ∈ E, if pass i p then (0:ℝ) else 1) ≤
      2 * (C/(b:ℝ)^218)) :
    (∑ p ∈ E, |1-kept μ accept pass p|) ≤ C/(b:ℝ)^216 := by
  have hc : 0 ≤ C := (Nat.cast_nonneg _).trans hC
  have he (p : Pair) : |1-kept μ accept pass p| =
      ∑ i, if accept i ∧ pass i p then 0 else μ i := by
    have hh : kept μ accept pass p + (∑ i, if accept i ∧ pass i p then 0 else μ i) = 1 := by
      unfold kept
      rw [← Finset.sum_add_distrib,← h1]
      exact Finset.sum_congr rfl fun i _ => by split <;> simp
    rw [show 1-kept μ accept pass p = _ from sub_eq_of_eq_add' hh.symm,
      abs_of_nonneg (Finset.sum_nonneg fun i _ => by split; exact le_rfl; exact hμ i)]
  simp_rw [he]
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ i, ((if accept i then 0 else μ i)*C + μ i*(2*(C/(b:ℝ)^218))) := by
      refine Finset.sum_le_sum fun i _ => ?_
      by_cases hi : accept i
      · simp only [hi,true_and,ite_true,zero_mul,zero_add]
        refine le_trans ?_ (mul_le_mul_of_nonneg_left (hend i hi) (hμ i))
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun p _ => by split <;> simp
      simp only [hi,false_and,ite_false,Finset.sum_const,nsmul_eq_mul]
      rw [mul_comm (μ i) C]
      exact (mul_le_mul_of_nonneg_right hC (hμ i)).trans
        (le_add_of_nonneg_right (mul_nonneg (hμ i) (by positivity)))
    _ ≤ (1/(b:ℝ)^218)*C + 2*(C/(b:ℝ)^218) := by
      rw [Finset.sum_add_distrib,← Finset.sum_mul,← Finset.sum_mul,h1,one_mul]
      exact add_le_add (mul_le_mul_of_nonneg_right hbad hc) le_rfl
    _ ≤ _ := by
      have hp : (0:ℝ) < b := by positivity
      have hh : 2 ≤ (b:ℝ) := by exact_mod_cast hb
      field_simp
      nlinarith only [mul_le_mul_of_nonneg_right (show (3:ℝ) ≤ (b:ℝ)^2 by nlinarith) hc]

theorem budget {J m : ℕ} (hj : 3*J ≤ b) (hm : m ≤ b) (hb : 2 ≤ b) :
    (J:ℝ)*(m^2+2*m)/(b:ℝ)^222 ≤ 1/(b:ℝ)^218 := by
  have hj' : 3*(J:ℝ) ≤ b := by exact_mod_cast hj
  have hm' : (m:ℝ) ≤ b := by exact_mod_cast hm
  have hb' : (2:ℝ) ≤ b := by exact_mod_cast hb
  have ht : (m:ℝ)^2+2*m ≤ 3*(b:ℝ)^2 := by nlinarith
  have hp : (0:ℝ) < b := by positivity
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg J),
    mul_le_mul_of_nonneg_right hj' (sq_nonneg (b:ℝ)),
    pow_le_pow_right₀ (show (1:ℝ) ≤ b by linarith) (by decide : 3 ≤ 4)]

end BPSW.MinorAverage

#check @BPSW.MinorAverage.loss
#check @BPSW.MinorAverage.budget
#print axioms BPSW.MinorAverage.loss
#print axioms BPSW.MinorAverage.budget
