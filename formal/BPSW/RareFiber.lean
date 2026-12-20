import BPSW.RarePower
import BPSW.ArcCauchy

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.RareFiber


open BPSW.RarePower

variable {A : Finset ℕ} {Y X J R : ℕ} {w : ℕ → ℂ}

theorem mass (ha : A.card ≤ Y) (hY : 0 < Y) (hw : ∀ a ∈ A, ‖w a‖ = 1/(Y:ℝ)) (J : ℕ) :
    (∑ f : Fin J → ↥A, ‖wt w f‖^2) ≤ 1/(Y:ℝ)^J := by
  have he (f : Fin J → ↥A) : ‖wt w f‖ = 1/(Y:ℝ)^J := by
    unfold wt
    rw [norm_prod]
    simp only [hw _ (Subtype.property _),Finset.prod_const,Finset.card_univ,
      Fintype.card_fin,div_pow,one_pow]
  simp only [he,Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,
    Fintype.card_coe,nsmul_eq_mul,Nat.cast_pow]
  refine (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr ha : (A.card:ℝ) ≤ Y) J)
    (sq_nonneg _)).trans_eq ?_
  field_simp

theorem bound (ha : A.card ≤ Y) (hY : 0 < Y) (hw : ∀ a ∈ A, ‖w a‖ = 1/(Y:ℝ))
    (h : ∀ a ∈ A, 0 < a ∧ a ≤ 2*Y) (hx : (2*Y)^J ≤ X)
    (hc : ∀ n : ℕ, (fiber A J n).card ≤ R) :
    (∑ n ∈ Finset.Icc 1 X, ‖coef A J w n‖^2) ≤ (R:ℝ) * (1/(Y:ℝ)^J) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (mass ha hY hw J) (Nat.cast_nonneg R))
  rw [← Finset.sum_fiberwise_of_maps_to (maps h hx) (fun f => ‖wt w f‖^2),
    Finset.mul_sum]
  exact Finset.sum_le_sum fun n _ => (ArcCauchy.single (fiber A J n) (wt w)).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hc n)) (Finset.sum_nonneg fun _ _ => sq_nonneg _))

end BPSW.RareFiber

#check @BPSW.RareFiber.mass
#check @BPSW.RareFiber.bound
#print axioms BPSW.RareFiber.mass
#print axioms BPSW.RareFiber.bound
