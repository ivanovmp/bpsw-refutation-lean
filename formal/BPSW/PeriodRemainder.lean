import BPSW.MasterDiagonal
import Mathlib.Algebra.Ring.Periodic

set_option Elab.async false

open scoped BigOperators ComplexConjugate

namespace BPSW.PeriodRemainder

/-- With zero sum on a complete period, an initial sum consists only of
the terms in the final incomplete period. -/
theorem sum_range_eq_remainder {A : Type*} [AddCommMonoid A]
    (f : ℕ → A) (P : ℕ) (hper : Function.Periodic f P)
    (hzero : ∑ i ∈ Finset.range P, f i = 0) (N : ℕ) :
    (∑ i ∈ Finset.range N, f i) = ∑ i ∈ Finset.range (N % P), f i := by
  have shift (k i : ℕ) : f (P * k + i) = f i := by
    rw [Nat.add_comm, Nat.mul_comm P k]
    exact hper.nat_mul k i
  have whole (k : ℕ) : (∑ i ∈ Finset.range (P * k), f i) = 0 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ, Finset.sum_range_add, ih, zero_add]
      exact (Finset.sum_congr rfl (fun i _ => shift k i)).trans hzero
  calc
    (∑ i ∈ Finset.range N, f i) =
        ∑ i ∈ Finset.range (P * (N / P) + N % P), f i := by
      rw [Nat.add_comm, Nat.mod_add_div]
    _ = ∑ i ∈ Finset.range (N % P), f (P * (N / P) + i) := by
      rw [Finset.sum_range_add, whole, zero_add]
    _ = _ := Finset.sum_congr rfl (fun i _ => shift (N / P) i)

/-- The initial sum is bounded by the size of one period. -/
theorem partial_le (f : ℕ → ℂ) (P : ℕ) (hP : 0 < P)
    (hper : ∀ i, f (i + P) = f i)
    (hzero : ∑ i ∈ Finset.range P, f i = 0)
    (hnorm : ∀ i, ‖f i‖ ≤ 1) (N : ℕ) :
    ‖∑ i ∈ Finset.range N, f i‖ ≤ (P : ℝ) := by
  rw [sum_range_eq_remainder f P hper hzero N]
  calc
    ‖∑ i ∈ Finset.range (N % P), f i‖ ≤ ∑ i ∈ Finset.range (N % P), ‖f i‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _i ∈ Finset.range (N % P), (1 : ℝ) :=
      Finset.sum_le_sum (fun i _ => hnorm i)
    _ = ((N % P : ℕ) : ℝ) := by simp
    _ ≤ (P : ℝ) := by exact_mod_cast (Nat.mod_lt N hP).le

/-- A product with a conjugate has the product of the two periods as
a period, and the same remainder bound applies. -/
theorem pair_le (f g : ℕ → ℂ) (m n : ℕ) (hm : 0 < m) (hn : 0 < n)
    (hf : ∀ i, f (i + m) = f i) (hg : ∀ i, g (i + n) = g i)
    (hzero : ∑ i ∈ Finset.range (m * n), f i * conj (g i) = 0)
    (hfn : ∀ i, ‖f i‖ ≤ 1) (hgn : ∀ i, ‖g i‖ ≤ 1) (N : ℕ) :
    ‖∑ i ∈ Finset.range N, f i * conj (g i)‖ ≤ ((m * n : ℕ) : ℝ) := by
  have hf' : Function.Periodic f m := hf
  have hg' : Function.Periodic g n := hg
  have hfmn : Function.Periodic f (m * n) := by
    rw [Nat.mul_comm]
    exact hf'.nat_mul n
  have hgmn : Function.Periodic g (m * n) := hg'.nat_mul m
  refine partial_le (fun i => f i * conj (g i)) (m * n) (Nat.mul_pos hm hn)
    (fun i => by rw [hfmn i, hgmn i]) hzero ?_ N
  intro i
  rw [norm_mul, Complex.norm_conj]
  simpa only [mul_one] using mul_le_mul (hfn i) (hgn i) (norm_nonneg _) zero_le_one

end BPSW.PeriodRemainder

#check @BPSW.PeriodRemainder.sum_range_eq_remainder
#check @BPSW.PeriodRemainder.partial_le
#check @BPSW.PeriodRemainder.pair_le
#print axioms BPSW.PeriodRemainder.sum_range_eq_remainder
#print axioms BPSW.PeriodRemainder.partial_le
#print axioms BPSW.PeriodRemainder.pair_le
