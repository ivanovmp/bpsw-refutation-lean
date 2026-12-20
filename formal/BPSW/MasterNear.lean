import BPSW.MasterPivot
import BPSW.MasterEnergy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option Elab.async false
open scoped BigOperators Classical
namespace BPSW.MasterNear

variable {ι : Type*} [Fintype ι] {n d : ℕ}

private theorem unit_mul_sub (x y : ℂ) (hx : ‖x‖ = 1) :
    ‖x * y - 1‖ ≤ ‖x - 1‖ + ‖y - 1‖ := by
  calc
    _ = ‖(x - 1) + x * (y - 1)‖ := by congr 1; ring
    _ ≤ ‖x - 1‖ + ‖x * (y - 1)‖ := norm_add_le _ _
    _ = _ := by rw [norm_mul, hx, one_mul]

private theorem unit_pow_sub (x : ℂ) (hx : ‖x‖ = 1) (k : ℕ) :
    ‖x ^ k - 1‖ ≤ k * ‖x - 1‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Nat.cast_succ, add_mul, one_mul, add_comm (_ * _)]
    exact (unit_mul_sub _ _ hx).trans (add_le_add le_rfl ih)

private theorem unit_prod_sub (f : Fin n → ℂ) (hf : ∀ i, ‖f i‖ = 1) (S : Finset (Fin n)) :
    ‖(∏ i ∈ S, f i) - 1‖ ≤ ∑ i ∈ S, ‖f i - 1‖ := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact (unit_mul_sub _ _ (hf i)).trans (add_le_add le_rfl ih)

/-- Accumulated mean error for one exponent word. -/
theorem word_error_le (z : Fin n → ι → ℂ) (hz : ∀ i j, ‖z i j‖ = 1)
    (e : Fin n → Fin d) :
    (∑ j, ‖(∏ i, z i j ^ (e i).val) - 1‖) ≤
      (d : ℝ) * ∑ i, ∑ j, ‖z i j - 1‖ := by
  calc
    _ ≤ ∑ j, ∑ i, (d : ℝ) * ‖z i j - 1‖ := by
      refine Finset.sum_le_sum fun j _ => (unit_prod_sub (fun i => z i j ^ (e i).val)
        (fun i => by rw [norm_pow, hz, one_pow]) _).trans ?_
      refine Finset.sum_le_sum fun i _ => (unit_pow_sub _ (hz i j) _).trans ?_
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (e i).isLt.le) (norm_nonneg _)
    _ = _ := by rw [Finset.sum_comm]; simp only [Finset.mul_sum]

/-- A quotient of two nearby words has a large mean in modulus.
The phase is common to all sample indices. -/
theorem quotient_large_mean (z : Fin n → ι → ℂ) (hz : ∀ i j, ‖z i j‖ = 1)
    (hsmall : 4 * (d : ℝ) * (∑ i, ∑ j, ‖z i j - 1‖) ≤ Fintype.card ι)
    (e f : Fin n → Fin d) (v : ι → ℂ) (c : ℂ) (hc : ‖c‖ = 1)
    (heq : ∀ j, v j * (∏ i, z i j ^ (f i).val) = c * (∏ i, z i j ^ (e i).val)) :
    (Fintype.card ι : ℝ) ≤ 2 * ‖∑ j, v j‖ := by
  let w (a : Fin n → Fin d) (j : ι) := ∏ i, z i j ^ (a i).val
  have hw (a : Fin n → Fin d) (j : ι) : ‖w a j‖ = 1 := by
    simp [w, norm_prod, norm_pow, hz]
  have hpoint (j : ι) : ‖v j - c‖ ≤ ‖w e j - 1‖ + ‖w f j - 1‖ := by
    calc
      _ = ‖(v j - c) * w f j‖ := by rw [norm_mul, hw, mul_one]
      _ = ‖c * (w e j - w f j)‖ := by
        rw [sub_mul, mul_sub c, show v j * w f j = c * w e j from heq j]
      _ = ‖w e j - w f j‖ := by rw [norm_mul, hc, one_mul]
      _ ≤ _ := by
        rw [norm_sub_rev (w f j) 1]
        exact norm_sub_le_norm_sub_add_norm_sub _ _ _
  have hs : ‖(∑ j, v j) - ∑ _j : ι, c‖ ≤
      (∑ j, ‖w e j - 1‖) + (∑ j, ‖w f j - 1‖) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => hpoint j)
  have he : (∑ j, ‖w e j - 1‖) ≤ _ := word_error_le z hz e
  have hf : (∑ j, ‖w f j - 1‖) ≤ _ := word_error_le z hz f
  have htot : ‖∑ _j : ι, c‖ = (Fintype.card ι : ℝ) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, norm_mul, hc, mul_one, Complex.norm_natCast]
  have hbound := norm_sub_norm_le (∑ _j : ι, c) (∑ j, v j)
  rw [htot, norm_sub_rev] at hbound
  linarith

end BPSW.MasterNear

#check @BPSW.MasterNear.word_error_le
#check @BPSW.MasterNear.quotient_large_mean
#print axioms BPSW.MasterNear.word_error_le
#print axioms BPSW.MasterNear.quotient_large_mean
