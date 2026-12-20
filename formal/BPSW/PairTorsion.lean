import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Zify

set_option Elab.async false

open scoped BigOperators Classical

namespace BPSW.PairTorsion

/-- Product of predecessor gcds over ordered distinct pairs. -/
def pairs (Q : Finset ℕ) : ℕ :=
  ∏ r ∈ Q, ∏ s ∈ Q.erase r, Nat.gcd (r - 1) (s - 1)

private theorem layer_le (b n : ℕ) : (2 * b) * n ≤ n * (n - 1) + b * (b + 1) := by
  by_cases hn : n = 0
  · simp [hn]
  have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
  have hConsecutive (x : ℤ) : 0 ≤ x * (x - 1) := by
    by_cases h : x ≤ 0
    · exact mul_nonneg_of_nonpos_of_nonpos h (by omega)
    · exact mul_nonneg (by omega) (by omega)
  zify [hn1]
  nlinarith only [hConsecutive ((n : ℤ) - b)]

private theorem min_succ (x a : ℕ) :
    min x (a + 1) = min x a + (if a < x then 1 else 0) := by
  by_cases h : a < x
  · rw [if_pos h, min_eq_right h.le, min_eq_right (Nat.succ_le_of_lt h)]
  · have hh : x ≤ a := le_of_not_gt h
    rw [if_neg h, min_eq_left hh, min_eq_left (hh.trans (Nat.le_succ a)), add_zero]

private theorem layer_pairs (Q : Finset ℕ) (v : ℕ → ℕ) (a : ℕ) :
    (∑ r ∈ Q, ∑ s ∈ Q.erase r, if a < min (v r) (v s) then 1 else 0) =
      (Q.filter fun r => a < v r).card * ((Q.filter fun r => a < v r).card - 1) := by
  let R := Q.filter fun r => a < v r
  calc
    _ = ∑ r ∈ Q, if a < v r then (R.erase r).card else 0 := by
      apply Finset.sum_congr rfl
      intro r _
      by_cases hr : a < v r
      · have hFilter : (Q.erase r).filter (fun s => a < v s) = R.erase r := by
          ext s
          simp only [R, Finset.mem_filter, Finset.mem_erase]
          tauto
        simp only [lt_min_iff, hr, true_and, ← Finset.sum_filter, hFilter]
        simp
      · simp [hr]
    _ = _ := by
      rw [← Finset.sum_filter]
      change (∑ r ∈ R, (R.erase r).card) = R.card * (R.card - 1)
      calc
        _ = ∑ _r ∈ R, (R.card - 1) := Finset.sum_congr rfl fun _ hr =>
          Finset.card_erase_of_mem hr
        _ = _ := by simp

/-- Comparison of the valuation sums with all contributions clipped at a. -/
private theorem clipped (Q : Finset ℕ) (v : ℕ → ℕ) (b a : ℕ) :
    (2 * b) * (∑ r ∈ Q, min (v r) a) ≤
      (∑ r ∈ Q, ∑ s ∈ Q.erase r, min (min (v r) (v s)) a) + (b * (b + 1)) * a := by
  induction a with
  | zero => simp
  | succ a ih =>
    have hLeft :
        (∑ r ∈ Q, min (v r) (a + 1)) =
          (∑ r ∈ Q, min (v r) a) + (Q.filter fun r => a < v r).card := by
      simp only [min_succ, Finset.sum_add_distrib, ← Finset.sum_filter]
      simp
    have hRight :
        (∑ r ∈ Q, ∑ s ∈ Q.erase r, min (min (v r) (v s)) (a + 1)) =
          (∑ r ∈ Q, ∑ s ∈ Q.erase r, min (min (v r) (v s)) a) +
            (Q.filter fun r => a < v r).card * ((Q.filter fun r => a < v r).card - 1) := by
      simp only [min_succ, Finset.sum_add_distrib]
      rw [layer_pairs]
    rw [hLeft, hRight, Nat.mul_add, Nat.mul_succ]
    have hLayer := layer_le b (Q.filter fun r => a < v r).card
    omega

/-- The diagonal-free predecessor gcd product controls the local gcd
product for every positive exponent modulus j. -/
theorem divides (Q : Finset ℕ) (hQ : ∀ r ∈ Q, 1 < r) (j b : ℕ) (hj : 0 < j) :
    (∏ r ∈ Q, Nat.gcd (r - 1) j) ^ (2 * b) ∣ pairs Q * j ^ (b * (b + 1)) := by
  have hSub (r : ℕ) (hr : r ∈ Q) : 0 < r - 1 := Nat.sub_pos_of_lt (hQ r hr)
  have hGcd (r : ℕ) (hr : r ∈ Q) : Nat.gcd (r - 1) j ≠ 0 :=
    (Nat.gcd_pos_of_pos_left j (hSub r hr)).ne'
  have hPair (r : ℕ) (hr : r ∈ Q) (s : ℕ) (_hs : s ∈ Q.erase r) :
      Nat.gcd (r - 1) (s - 1) ≠ 0 :=
    (Nat.gcd_pos_of_pos_left (s - 1) (hSub r hr)).ne'
  have hInner (r : ℕ) (hr : r ∈ Q) : (∏ s ∈ Q.erase r, Nat.gcd (r - 1) (s - 1)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (hPair r hr)
  have hPairs : pairs Q ≠ 0 := Finset.prod_ne_zero_iff.mpr hInner
  have hProd : (∏ r ∈ Q, Nat.gcd (r - 1) j) ≠ 0 := Finset.prod_ne_zero_iff.mpr hGcd
  apply (Nat.factorization_le_iff_dvd (pow_ne_zero _ hProd)
    (mul_ne_zero hPairs (pow_ne_zero _ hj.ne'))).mp
  intro p
  let v (r : ℕ) := (r - 1).factorization p
  have hG :
      (∏ r ∈ Q, Nat.gcd (r - 1) j).factorization p =
        ∑ r ∈ Q, min (v r) (j.factorization p) := by
    rw [Nat.factorization_prod_apply hGcd]
    apply Finset.sum_congr rfl
    intro r hr
    rw [Nat.factorization_gcd (hSub r hr).ne' hj.ne', Finsupp.inf_apply]
  have hP : (pairs Q).factorization p = ∑ r ∈ Q, ∑ s ∈ Q.erase r, min (v r) (v s) := by
    unfold pairs
    rw [Nat.factorization_prod_apply hInner]
    apply Finset.sum_congr rfl
    intro r hr
    rw [Nat.factorization_prod_apply (hPair r hr)]
    apply Finset.sum_congr rfl
    intro s hs
    rw [Nat.factorization_gcd (hSub r hr).ne' (hSub s (Finset.mem_of_mem_erase hs)).ne',
      Finsupp.inf_apply]
  simp only [Nat.factorization_mul hPairs (pow_ne_zero _ hj.ne'), Nat.factorization_pow,
    Finsupp.add_apply, Finsupp.smul_apply, Nat.nsmul_eq_mul, hG, hP]
  refine (clipped Q v b (j.factorization p)).trans (Nat.add_le_add_right ?_ _)
  exact Finset.sum_le_sum fun r _ =>
    Finset.sum_le_sum fun s _ => min_le_left (min (v r) (v s)) _

end BPSW.PairTorsion

#check @BPSW.PairTorsion.divides
#print axioms BPSW.PairTorsion.divides
