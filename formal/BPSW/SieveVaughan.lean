import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Tactic.Ring

set_option Elab.async false
open scoped BigOperators Classical ArithmeticFunction
open ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

namespace BPSW.SieveVaughan

abbrev AF := ArithmeticFunction ℝ

noncomputable def lo (U : ℕ) (f : AF) : AF :=
  ⟨fun n => if n ≤ U then f n else 0, by simp⟩

noncomputable def shortMu (U : ℕ) : AF := lo U μ

noncomputable def shortMix (U : ℕ) : AF := lo U Λ * shortMu U

noncomputable def longMu (U : ℕ) : AF := ((μ : AF) - shortMu U) * ζ

noncomputable def longLambda (U : ℕ) : AF := Λ - lo U Λ

theorem identity (U : ℕ) :
    Λ = shortMu U * log + lo U Λ - shortMix U * ζ + longMu U * longLambda U := by
  unfold shortMix longMu longLambda
  rw [sub_mul, coe_moebius_mul_coe_zeta, ← vonMangoldt_mul_zeta]
  ring

variable {U n : ℕ}

theorem shortMu_zero (h : U < n) : shortMu U n = 0 := if_neg (not_le.mpr h)

theorem shortMix_zero (h : U^2 < n) : shortMix U n = 0 := by
  rw [shortMix, mul_apply]
  refine Finset.sum_eq_zero fun x hx => ?_
  have he := (Nat.mem_divisorsAntidiagonal.mp hx).1
  by_cases ha : x.1 ≤ U
  · have hb : U < x.2 := by
      by_contra! hle
      apply h.not_ge
      rw [← he, pow_two]
      exact Nat.mul_le_mul ha hle
    rw [shortMu_zero hb, mul_zero]
  · have hl : lo U Λ x.1 = 0 := if_neg ha
    rw [hl, zero_mul]

theorem longMu_zero (h : n ≤ U) : longMu U n = 0 := by
  rw [longMu, coe_mul_zeta_apply]
  refine Finset.sum_eq_zero fun i hi => ?_
  have hiu := (Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hi).2)
    (Nat.mem_divisors.mp hi).1).trans h
  change (μ : AF) i - (if i ≤ U then (μ : AF) i else 0) = 0
  rw [if_pos hiu, sub_self]

theorem longLambda_zero (h : n ≤ U) : longLambda U n = 0 := by
  change Λ n - (if n ≤ U then Λ n else 0) = 0
  rw [if_pos h,sub_self]

private theorem mu_bound (n : ℕ) : |(μ : AF) n| ≤ 1 := by
  rw [intCoe_apply]
  exact_mod_cast (abs_moebius_le_one (n := n))

theorem shortMu_bound (U n : ℕ) : |shortMu U n| ≤ 1 := by
  change |if n ≤ U then (μ : AF) n else 0| ≤ 1
  split
  · exact mu_bound _
  · simp

theorem shortMix_bound (U n : ℕ) : |shortMix U n| ≤ Real.log n := by
  rw [shortMix, mul_apply, Nat.sum_divisorsAntidiagonal fun i j => lo U Λ i * shortMu U j,
    ← vonMangoldt_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul]
  refine (mul_le_of_le_one_right (abs_nonneg _) (shortMu_bound _ _)).trans ?_
  change |if i ≤ U then Λ i else 0| ≤ Λ i
  split <;> simp [abs_of_nonneg vonMangoldt_nonneg,vonMangoldt_nonneg]

theorem longMu_bound (U n : ℕ) : |longMu U n| ≤ n.divisors.card := by
  rw [longMu, coe_mul_zeta_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have h (i : ℕ) : |((μ : AF) - shortMu U) i| ≤ 1 := by
    change |(μ : AF) i - (if i ≤ U then (μ : AF) i else 0)| ≤ 1
    split
    · simp
    · rw [sub_zero]; exact mu_bound _
  simpa using Finset.sum_le_sum (s := n.divisors) (fun i _ => h i)

theorem longLambda_bound (U n : ℕ) : |longLambda U n| ≤ Real.log n := by
  refine le_trans ?_ vonMangoldt_le_log
  change |Λ n - (if n ≤ U then Λ n else 0)| ≤ Λ n
  split <;> simp [abs_of_nonneg vonMangoldt_nonneg,vonMangoldt_nonneg]

end BPSW.SieveVaughan

#check @BPSW.SieveVaughan.identity
#check @BPSW.SieveVaughan.shortMu_zero
#check @BPSW.SieveVaughan.shortMix_zero
#check @BPSW.SieveVaughan.longMu_zero
#check @BPSW.SieveVaughan.longLambda_zero
#check @BPSW.SieveVaughan.shortMu_bound
#check @BPSW.SieveVaughan.shortMix_bound
#check @BPSW.SieveVaughan.longMu_bound
#check @BPSW.SieveVaughan.longLambda_bound
#print axioms BPSW.SieveVaughan.identity
#print axioms BPSW.SieveVaughan.shortMu_zero
#print axioms BPSW.SieveVaughan.shortMix_zero
#print axioms BPSW.SieveVaughan.longMu_zero
#print axioms BPSW.SieveVaughan.longLambda_zero
#print axioms BPSW.SieveVaughan.shortMu_bound
#print axioms BPSW.SieveVaughan.shortMix_bound
#print axioms BPSW.SieveVaughan.longMu_bound
#print axioms BPSW.SieveVaughan.longLambda_bound
