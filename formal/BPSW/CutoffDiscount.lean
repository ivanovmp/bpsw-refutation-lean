import BPSW.PoolDyadic

set_option Elab.async false
set_option maxHeartbeats 600000
open scoped BigOperators Classical
open ArithmeticFunction

namespace BPSW.CutoffDiscount

private theorem log_two_ge_half : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have h := Real.log_le_sub_one_of_pos (show 0 < (2 : ℝ)⁻¹ by positivity)
  rw [Real.log_inv] at h
  norm_num at h ⊢
  linarith

private theorem exp_neg_two_mul_le_sub {g : ℝ} (hg : 0 ≤ g) (hh : g ≤ 1 / 2) :
    Real.exp (-(2 * g)) ≤ 1 - g := by
  rw [Real.exp_neg, ← one_div, div_le_iff₀ (Real.exp_pos _), mul_comm]
  refine le_trans ?_
    (mul_le_mul_of_nonneg_right (Real.add_one_le_exp (2 * g)) (by linarith))
  have h := mul_nonneg hg (show 0 ≤ 1 - 2 * g by linarith)
  nlinarith

/-- A lower bound for the product of the local discounts above a dyadic cutoff. -/
theorem lower {n R D : ℕ} (hn : 2 ≤ n) (P : Finset ℕ)
    (hp : ∀ p ∈ P, p.Prime ∧ 2^n < p ∧ p ≤ 2^(n*R)) :
    Real.exp (-(96 * (D : ℝ) * R)) ≤ ∏ p ∈ P, (1 - 1/(p.totient : ℝ))^D := by
  let g := fun p : ℕ => 1 / (p.totient : ℝ)
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hl (p : ℕ) (hP : p ∈ P) : (n : ℝ) / 2 ≤ Real.log p := by
    have hpow : (2 : ℝ)^n ≤ p := by exact_mod_cast (hp p hP).2.1.le
    calc
      _ ≤ (n : ℝ) * Real.log 2 := by
        have h := mul_le_mul_of_nonneg_left log_two_ge_half hn0.le
        linarith
      _ = Real.log ((2 : ℝ)^n) := (Real.log_pow _ _).symm
      _ ≤ Real.log p := Real.log_le_log (by positivity) hpow
  have hg (p : ℕ) (hP : p ∈ P) : 0 ≤ g p ∧ g p ≤ 1 / 2 ∧ g p ≤ 2 / (p : ℝ) := by
    have hpp := (hp p hP).1
    have hp4 : (4 : ℝ) ≤ p := by
      have hfour : 4 ≤ (2 : ℕ)^n := calc
        4 = (2 : ℕ)^2 := by norm_num
        _ ≤ _ := Nat.pow_le_pow_right (by decide) hn
      exact_mod_cast hfour.trans (hp p hP).2.1.le
    have hden : 0 < (p : ℝ) - 1 := by linarith
    have hp0 : 0 < (p : ℝ) := by linarith
    change 0 ≤ 1 / (p.totient : ℝ) ∧ _
    simp only [g, Nat.totient_prime hpp, Nat.cast_sub hpp.one_le, Nat.cast_one]
    refine ⟨div_nonneg (by norm_num) hden.le, ?_, ?_⟩
    · exact one_div_le_one_div_of_le (by norm_num) (by linarith)
    · apply (div_le_div_iff₀ hden hp0).2
      linarith
  have hs : (∑ p ∈ P, vonMangoldt p / (p : ℝ)) ≤ 12 * ((n * R : ℕ) : ℝ) := by
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (t := Finset.Icc 1 (2^(n*R))) ?_ ?_)
      (PoolDyadic.first (n*R))
    · intro p hP
      exact Finset.mem_Icc.mpr ⟨(hp p hP).1.one_le, (hp p hP).2.2⟩
    · intro p _ _
      exact div_nonneg vonMangoldt_nonneg (Nat.cast_nonneg _)
  have hr : (∑ p ∈ P, 1 / (p : ℝ)) ≤ 24 * (R : ℝ) := by
    refine le_of_mul_le_mul_left ?_ hn0
    calc
      _ = ∑ p ∈ P, (n : ℝ) * (1 / (p : ℝ)) := Finset.mul_sum ..
      _ ≤ ∑ p ∈ P, 2 * (vonMangoldt p / (p : ℝ)) := by
        apply Finset.sum_le_sum
        intro p hP
        rw [vonMangoldt_apply_prime (hp p hP).1]
        have h := mul_le_mul_of_nonneg_right (hl p hP)
          (show 0 ≤ (2 : ℝ) / p by positivity)
        convert h using 1 <;> ring
      _ = 2 * ∑ p ∈ P, vonMangoldt p / (p : ℝ) := (Finset.mul_sum ..).symm
      _ ≤ _ := by
        rw [Nat.cast_mul] at hs
        linarith
  have ht : (∑ p ∈ P, 2 * g p) ≤ 96 * (R : ℝ) := by
    calc
      _ ≤ ∑ p ∈ P, 4 * (1 / (p : ℝ)) := by
        apply Finset.sum_le_sum
        intro p hP
        calc
          _ ≤ 2 * (2 / (p : ℝ)) :=
            mul_le_mul_of_nonneg_left (hg p hP).2.2 (by norm_num)
          _ = _ := by ring
      _ = 4 * ∑ p ∈ P, 1 / (p : ℝ) := (Finset.mul_sum ..).symm
      _ ≤ _ := by linarith
  calc
    _ ≤ Real.exp (∑ p ∈ P, -(D : ℝ) * (2 * g p)) := by
      apply Real.exp_le_exp.mpr
      rw [← Finset.mul_sum]
      have h := mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg D : (0 : ℝ) ≤ D)
      linarith
    _ = ∏ p ∈ P, Real.exp (-(D : ℝ) * (2 * g p)) := Real.exp_sum ..
    _ ≤ _ := by
      apply Finset.prod_le_prod (fun p _ => (Real.exp_pos _).le)
      intro p hP
      rw [show -(D : ℝ) * (2 * g p) = (D : ℝ) * (-(2 * g p)) by ring,
        Real.exp_nat_mul]
      exact pow_le_pow_left₀ (Real.exp_pos _).le
        (exp_neg_two_mul_le_sub (hg p hP).1 (hg p hP).2.1) D

end BPSW.CutoffDiscount

#check @BPSW.CutoffDiscount.lower
#print axioms BPSW.CutoffDiscount.lower
