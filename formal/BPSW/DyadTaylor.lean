import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option Elab.async false
set_option maxHeartbeats 650000

open scoped BigOperators

namespace BPSW.DyadTaylor

private noncomputable def remainder (k : ℕ) (x : ℝ) :=
  -Real.log (1+x) - ∑ j ∈ Finset.Ioc 0 k, (-1 : ℝ)^j*x^j/(j : ℝ)

private theorem next (k : ℕ) :
    remainder (k+1) = fun x => remainder k x - (-1 : ℝ)^(k+1)*x^(k+1)/(↑(k+1 : ℕ) : ℝ) := by
  funext x
  unfold remainder
  rw [Finset.sum_Ioc_succ_top (Nat.zero_le k)]
  ring

private theorem diff (k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    HasDerivAt (remainder k) (-((-1 : ℝ)^k)*x^k/(1+x)) x := by
  have hx₀ : 1+x ≠ 0 := by linarith
  induction k with
  | zero =>
    have h := (((hasDerivAt_id' x).const_add (1 : ℝ)).log hx₀).fun_neg
    have hzero : remainder 0 = fun y => -Real.log (1+y) := by
      funext y
      simp [remainder]
    rw [hzero]
    simpa only [pow_zero, mul_one, neg_div] using! h
  | succ k ih =>
    have hk : (↑(k+1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hc : HasDerivAt
        (fun y : ℝ => (-1 : ℝ)^(k+1)*y^(k+1)/(↑(k+1 : ℕ) : ℝ))
        ((-1 : ℝ)^(k+1)*x^k) x := by
      have hd := ((hasDerivAt_pow (k+1) x).const_mul ((-1 : ℝ)^(k+1))).div_const (↑(k+1 : ℕ) : ℝ)
      have he : (-1 : ℝ)^(k+1)*(↑(k+1 : ℕ)*x^(k+1-1))/(↑(k+1 : ℕ) : ℝ) =
          (-1 : ℝ)^(k+1)*x^k := by
        rw [Nat.add_sub_cancel]
        field_simp [hk]
      rwa [he] at hd
    rw [next]
    have he : -((-1 : ℝ)^(k+1))*x^(k+1)/(1+x) =
        -((-1 : ℝ)^k)*x^k/(1+x) - (-1 : ℝ)^(k+1)*x^k := by
      rw [pow_succ (-1 : ℝ) k, pow_succ x k]
      field_simp [hx₀]
      ring
    rw [he]
    exact ih.sub hc

theorem bound (x : ℝ) (hx : 0 ≤ x) (k : ℕ) :
    |-(Real.log (1+x)) - ∑ j ∈ Finset.Ioc 0 k, (-1 : ℝ)^j*x^j/(j : ℝ)| ≤ x^(k+1) := by
  have hz : remainder k 0 = 0 := by
    unfold remainder
    have hsum : (∑ j ∈ Finset.Ioc 0 k, (-1 : ℝ)^j*(0 : ℝ)^j/(j : ℝ)) = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      rw [zero_pow (Nat.ne_of_gt (Finset.mem_Ioc.mp hj).1), mul_zero, zero_div]
    rw [add_zero, Real.log_one, neg_zero, hsum, sub_zero]
  have hD (y : ℝ) (hy : y ∈ Set.Icc 0 x) : ‖deriv (remainder k) y‖ ≤ x^k := by
    have hp : 0 < 1+y := by linarith only [hy.1]
    rw [(diff k hy.1).deriv, Real.norm_eq_abs]
    simp only [abs_div, abs_mul, abs_neg, abs_pow, abs_one, one_pow, one_mul,
      abs_of_nonneg hy.1, abs_of_pos hp]
    exact (div_le_self (pow_nonneg hy.1 _) (by linarith only [hy.1])).trans
      (pow_le_pow_left₀ hy.1 hy.2 _)
  have h := (convex_Icc 0 x).norm_image_sub_le_of_norm_deriv_le
    (fun y hy => (diff k hy.1).differentiableAt) hD ⟨le_rfl,hx⟩ ⟨hx,le_rfl⟩
  change |remainder k x| ≤ x^(k+1)
  simpa only [hz, sub_zero, Real.norm_eq_abs, abs_of_nonneg hx, pow_succ] using h

end BPSW.DyadTaylor

#check @BPSW.DyadTaylor.bound
#print axioms BPSW.DyadTaylor.bound
