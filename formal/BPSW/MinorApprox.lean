import BPSW.ArcCauchy

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.MinorApprox


theorem transfer {α : Type} (S : Finset α) (a : α → ℂ) (count : α → ℕ) (p : α → ℝ)
    {μ D κ B e C : ℝ} (hd : 0 ≤ D) (hk : 0 ≤ κ) (hk' : κ ≤ 1) (hb : 0 ≤ B)
    (he : 0 ≤ e)
    (ht : (μ:ℂ) = ∑ z ∈ S, (count z:ℂ)*a z)
    (ha : (∑ z ∈ S, ‖a z‖) ≤ C)
    (hp : e*C*B ≤ 1)
    (hr : ∀ z ∈ S, |(count z:ℝ) - D*κ*p z| ≤ D*e)
    (hi : ‖∑ z ∈ S, (p z:ℂ)*a z‖*B ≤ 15) :
    μ * B ≤ 16 * D := by
  let M := ∑ z ∈ S, (p z:ℂ)*a z
  have h1 : ‖(μ:ℂ) - (↑(D*κ):ℂ)*M‖ ≤ D*e*C := by
    unfold M
    rw [ht,Finset.mul_sum,← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ha (mul_nonneg hd he))
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun z hz => ?_
    rw [← mul_assoc,← sub_mul,norm_mul,← Complex.ofReal_mul,← Complex.ofReal_natCast,
      ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hr z hz) (norm_nonneg _)
  have h2 := norm_le_norm_sub_add (μ:ℂ) ((↑(D*κ):ℂ)*M)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_real,
    Real.norm_of_nonneg (mul_nonneg hd hk)] at h2
  refine (mul_le_mul_of_nonneg_right ((le_abs_self μ).trans (h2.trans
    (add_le_add h1 le_rfl))) hb).trans ?_
  calc
    _ = D*(e*C*B) + D*κ*(‖M‖*B) := by ring
    _ ≤ D*1 + D*κ*15 := add_le_add (mul_le_mul_of_nonneg_left hp hd)
      (mul_le_mul_of_nonneg_left hi (mul_nonneg hd hk))
    _ ≤ _ := by linarith only [mul_le_of_le_one_right hd hk']

end BPSW.MinorApprox

#check @BPSW.MinorApprox.transfer
#print axioms BPSW.MinorApprox.transfer
