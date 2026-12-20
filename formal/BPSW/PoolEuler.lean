import Mathlib.Analysis.Complex.Exponential
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option Elab.async false
open scoped BigOperators

namespace BPSW.PoolEuler

private theorem reciprocal_step {x : ℝ} (hx : 0 < x) :
    1/(x+1)^2 ≤ 1/x - 1/(x+1) := by
  have hx' : 0 < x+1 := by positivity
  calc
    _ ≤ 1/(x*(x+1)) := by
      apply one_div_le_one_div_of_le (mul_pos hx hx')
      rw [pow_two]
      exact mul_le_mul_of_nonneg_right (by linarith) hx'.le
    _ = _ := by
      field_simp
      ring

private theorem reciprocal_sum (n : ℕ) :
    (∑ r ∈ Finset.Ioc 1 (n+1), (1 : ℝ)/(r : ℝ)^2) ≤ 1 - 1/(↑(n+1 : ℕ) : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Ioc_succ_top (show 1 ≤ n+1 by omega)]
    have hs := reciprocal_step (x := (↑(n+1 : ℕ) : ℝ)) (by positivity)
    push_cast at ih hs ⊢
    linarith only [ih,hs]

theorem bound {S : Finset ℕ} (h : ∀ r ∈ S, 1 < r) :
    (∏ r ∈ S, ((4/(r : ℝ))^2 + 1)) ≤ Real.exp 16 := by
  let n := S.sup id
  have hSubset : S ⊆ Finset.Ioc 1 (n+1) := by
    intro r hr
    have hrn : r ≤ n := Finset.le_sup (f := id) hr
    exact Finset.mem_Ioc.mpr ⟨h r hr,hrn.trans (Nat.le_succ n)⟩
  have hSum : (∑ r ∈ S, (1 : ℝ)/(r : ℝ)^2) ≤ 1 := by
    calc
      _ ≤ ∑ r ∈ Finset.Ioc 1 (n+1), (1 : ℝ)/(r : ℝ)^2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hSubset (fun _ _ _ => by positivity)
      _ ≤ 1 - 1/(↑(n+1 : ℕ) : ℝ) := reciprocal_sum n
      _ ≤ _ := sub_le_self _ (by positivity)
  have hScale : (∑ r ∈ S, (4/(r : ℝ))^2) = 16 * ∑ r ∈ S, (1 : ℝ)/(r : ℝ)^2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ => by rw [div_pow]; ring
  calc
    _ = ∏ r ∈ S, (1 + (4/(r : ℝ))^2) := Finset.prod_congr rfl fun _ _ => add_comm _ _
    _ ≤ Real.exp (∑ r ∈ S, (4/(r : ℝ))^2) := Real.prod_one_add_le_exp_sum _ (fun _ => sq_nonneg _)
    _ ≤ _ := by
      rw [hScale]
      exact Real.exp_le_exp.mpr (by linarith only [hSum])

end BPSW.PoolEuler

#check @BPSW.PoolEuler.bound
#print axioms BPSW.PoolEuler.bound
