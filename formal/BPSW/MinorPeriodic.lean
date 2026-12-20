import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Data.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith

set_option Elab.async false

open scoped BigOperators

namespace BPSW.MinorPeriodic

private theorem remainder (g : ℕ → ℝ) (m : ℕ) (hp : Function.Periodic g m)
    (hzero : ∑ i ∈ Finset.range m, g i = 0) (N : ℕ) :
    (∑ i ∈ Finset.range N, g i) = ∑ i ∈ Finset.range (N % m), g i := by
  have shift (k i : ℕ) : g (m*k+i) = g i := by
    rw [Nat.add_comm, Nat.mul_comm m k]
    exact hp.nat_mul k i
  have whole (k : ℕ) : (∑ i ∈ Finset.range (m*k), g i) = 0 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ, Finset.sum_range_add, ih, zero_add]
      exact (Finset.sum_congr rfl (fun i _ => shift k i)).trans hzero
  calc
    (∑ i ∈ Finset.range N, g i) =
        ∑ i ∈ Finset.range (m*(N/m)+N%m), g i := by
      rw [Nat.add_comm, Nat.mod_add_div]
    _ = ∑ i ∈ Finset.range (N%m), g (m*(N/m)+i) := by
      rw [Finset.sum_range_add, whole, zero_add]
    _ = _ := Finset.sum_congr rfl (fun i _ => shift (N/m) i)

/-- The mass of a half-open interval differs from its length times the
period average by at most two. -/
theorem bound (f : ℕ → ℝ) (m : ℕ) (hm : 0 < m)
    (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1/(m:ℝ)) (hp : ∀ i, f (i+m) = f i)
    (a b : ℕ) (hab : a ≤ b) :
    |(∑ i ∈ Finset.Ico a b, f i) -
      ((b:ℝ)-a)*((∑ i : Fin m, f i.val)/(m:ℝ))| ≤ 2 := by
  rw [Fin.sum_univ_eq_sum_range]
  let c := (∑ i ∈ Finset.range m, f i)/(m:ℝ)
  let g (i : ℕ) := f i - c
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  have hc₀ : 0 ≤ c :=
    div_nonneg (Finset.sum_nonneg (fun i _ => (hf i).1)) hm'.le
  have hc₁ : c ≤ 1/(m:ℝ) := by
    apply (div_le_iff₀ hm').2
    calc
      _ ≤ ∑ _ ∈ Finset.range m, (1:ℝ)/(m:ℝ) :=
        Finset.sum_le_sum (fun i _ => (hf i).2)
      _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm]
  have hsmall (i : ℕ) : |g i| ≤ 1/(m:ℝ) := by
    change |f i - c| ≤ _
    exact abs_le.mpr ⟨by linarith only [hc₁, (hf i).1],
      by linarith only [hc₀, (hf i).2]⟩
  have hzero : ∑ i ∈ Finset.range m, g i = 0 := by
    simp only [g, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, c,
      mul_div_cancel₀ _ hm'.ne', sub_self]
  have hg : Function.Periodic g m := fun i => by simp only [g, hp i]
  have hprefix (N : ℕ) : |∑ i ∈ Finset.range N, g i| ≤ 1 := by
    rw [remainder g m hg hzero N]
    calc
      _ ≤ ∑ i ∈ Finset.range (N%m), |g i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ ∈ Finset.range (N%m), (1:ℝ)/(m:ℝ) :=
        Finset.sum_le_sum (fun i _ => hsmall i)
      _ ≤ 1 := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one_div]
        apply (div_le_iff₀ hm').2
        rw [one_mul]
        exact_mod_cast (Nat.mod_lt N hm).le
  have he : (∑ i ∈ Finset.Ico a b, g i) =
      (∑ i ∈ Finset.Ico a b, f i)-((b:ℝ)-a)*c := by
    change (∑ i ∈ Finset.Ico a b, (f i-c)) = _
    rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hab]
  change |(∑ i ∈ Finset.Ico a b, f i)-((b:ℝ)-a)*c| ≤ 2
  rw [← he, Finset.sum_Ico_eq_sub g hab]
  calc
    _ ≤ |∑ i ∈ Finset.range b, g i| + |∑ i ∈ Finset.range a, g i| := abs_sub _ _
    _ ≤ 2 := by linarith only [hprefix a, hprefix b]

end BPSW.MinorPeriodic

#check @BPSW.MinorPeriodic.bound
#print axioms BPSW.MinorPeriodic.bound
