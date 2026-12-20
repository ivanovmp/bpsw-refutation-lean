import BPSW.MassBox

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical
open Filter

namespace BPSW.MassSqueeze

open BPSW.MassBox

variable {n : ℕ} {S T : Finset ℕ} {c : ℝ} {w G : ℕ → ℝ}

noncomputable def excess (P : Finset ℕ) (f : ℕ → ℝ) (c : ℝ) :=
  ∑ p ∈ P, (f p-c)

theorem difference (hS : primes n ⊆ S) (hT : primes n ⊆ T)
    (w : ℕ → ℝ) (c : ℝ) :
    (∑ p ∈ S, w p) - c*T.card =
      excess (primes n) w c + ((∑ p ∈ S \ primes n, w p) - c*(T \ primes n).card) := by
  have he := Finset.sum_sdiff hS (f := w)
  have ht := Finset.card_sdiff_add_card_eq_card hT
  rw [excess,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,← ht,Nat.cast_add]
  linarith only [he]

theorem bound {D : ℝ} (hS : primes n ⊆ S) (hT : primes n ⊆ T)
    (hc : 0 ≤ c) (hP : 1/4 ≤ scale n*(primes n).card)
    (hR : -(c/64) ≤ scale n*((∑ p ∈ S, w p) - c*T.card))
    (hF : scale n*(∑ p ∈ S \ primes n, w p) ≤
      scale n*(∑ p ∈ T \ primes n, G p*w p) + c/64)
    (hG : ∀ p ∈ T \ primes n, G p ≤ 1)
    (hD : scale n*(∑ p ∈ T \ primes n, G p*(w p-c)) ≤ D)
    (he : D ≤ c/16) :
    c/8 ≤ scale n*∑ p ∈ primes n, w p := by
  have hs : 0 ≤ scale n := by
    rcases Nat.eq_zero_or_pos n with hz|hz
    · simp [scale,hz]
    exact div_nonneg (Real.log_nonneg (by exact_mod_cast (show 1 ≤ 2*n by omega)))
      (Nat.cast_nonneg _)
  have hu : ∑ p ∈ T \ primes n, G p*c ≤ c*(T \ primes n).card := by
    calc
      _ ≤ ∑ _p ∈ T \ primes n, c := Finset.sum_le_sum fun p hp =>
        mul_le_of_le_one_left hc (hG p hp)
      _ = _ := by rw [Finset.sum_const,nsmul_eq_mul,mul_comm]
  rw [difference hS hT,excess,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul] at hR
  simp only [mul_sub,Finset.sum_sub_distrib] at hD
  linarith only [hR,hF,hD,he,mul_le_mul_of_nonneg_left hu hs,mul_le_mul_of_nonneg_left hP hc,hc]

end BPSW.MassSqueeze

#check @BPSW.MassSqueeze.difference
#check @BPSW.MassSqueeze.bound
#print axioms BPSW.MassSqueeze.difference
#print axioms BPSW.MassSqueeze.bound
