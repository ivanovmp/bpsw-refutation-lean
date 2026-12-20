import BPSW.PrimeSift

set_option Elab.async false
set_option exponentiation.threshold 1024
set_option maxHeartbeats 850000
open scoped BigOperators Classical
open BPSW.ShortPair BPSW.PrimeModel BPSW.PrimeMask BPSW.PrimeSift

namespace BPSW.PrimeUpper

variable {N : ℝ} {m z A B : ℕ}

theorem threshold (hn : 1 ≤ N) :
    ∃ z : ℕ, 1 ≤ z ∧ (z:ℝ)^880 ≤ N ∧ N < ((z:ℝ)+1)^880 := by
  have he : ∃ t : ℕ, N < (t:ℝ)^880 := by
    obtain ⟨t,ht⟩ := exists_nat_gt N
    exact ⟨t,ht.trans_le (le_self_pow₀ (hn.trans ht.le) (by decide))⟩
  have h := Nat.find_spec he
  cases ht : Nat.find he with
  | zero =>
    rw [ht,Nat.cast_zero,zero_pow (by decide)] at h
    linarith
  | succ z =>
    have hl := le_of_not_gt (Nat.find_min he (show z < Nat.find he by omega))
    rw [ht,Nat.cast_succ] at h
    refine ⟨z,?_,hl,h⟩
    by_contra! hz
    rw [show z = 0 by omega,Nat.cast_zero,zero_add,one_pow] at h
    exact (not_lt.mpr hn) h

theorem residue (hn : 1 ≤ N) (hz : 1 ≤ z) (hl : (z:ℝ)^880 ≤ N) :
    ((z:ℝ)^440+z) * Real.log N ≤ 4*N := by
  have hp : 0 < N := zero_lt_one.trans_le hn
  have hh : (z:ℝ)^440 ≤ Real.sqrt N := by
    refine (Real.le_sqrt (by positivity) hp.le).mpr ?_
    rw [← pow_mul]
    exact hl
  have hf : (z:ℝ) ≤ (z:ℝ)^440 := le_self_pow₀ (by exact_mod_cast hz) (by decide)
  have he : Real.log N ≤ 2 * Real.sqrt N := by
    have hu := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hp)
    rw [Real.log_sqrt hp.le] at hu
    linarith
  calc
    _ ≤ 2 * Real.sqrt N * (2 * Real.sqrt N) :=
      mul_le_mul (by linarith only [hf,hh]) he (Real.log_nonneg hn) (by positivity)
    _ = _ := by nlinarith only [Real.sq_sqrt hp.le]

theorem main_bound (hn : 1 ≤ N) (hz : 1 ≤ z) (hm : 0 < m)
    (hu : N < ((z:ℝ)+1)^880) :
    model (mask m z) inv * m.totient * Real.log N ≤ 880*(m:ℝ) := by
  have hp : 0 ≤ model (mask m z) inv := by
    refine Finset.prod_nonneg fun r hr => sub_nonneg.mpr ?_
    exact (limits hr).2.1.trans (by norm_num)
  have hh := Real.log_le_log (zero_lt_one.trans_le hn) hu.le
  rw [Real.log_pow] at hh
  norm_num only [Nat.cast_ofNat] at hh
  refine (mul_le_mul_of_nonneg_left hh (mul_nonneg hp (Nat.cast_nonneg _))).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (PrimeMask.bound hz hm) (by norm_num)

theorem bound (a : ℕ) (hab : A ≤ B) (hm : 0 < m) (hn : 1 ≤ scale A B m) :
    ((primes A B m a).card:ℝ) * m.totient * Real.log (scale A B m) ≤
      1764 * ((B:ℝ)-A) := by
  let N := scale A B m
  have hp : 0 < N := zero_lt_one.trans_le hn
  obtain ⟨z,hz,hl,hu⟩ := threshold hn
  have ht := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (upper a hab hm hz)
    (Nat.cast_nonneg (α := ℝ) m.totient)) (Real.log_nonneg hn)
  have he : N * m = (B:ℝ) - A := div_mul_cancel₀ _ (by positivity)
  have h₁ := mul_le_mul_of_nonneg_left (main_bound hn hz hm hu) hp.le
  have h₂ := mul_le_mul_of_nonneg_left (residue hn hz hl) (Nat.cast_nonneg (α := ℝ) m.totient)
  have h₃ := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.totient_le m)) hp.le
  change scale A B m * m = _ at he
  unfold N at h₁ h₃
  linarith only [ht,h₁,h₂,h₃,he]

theorem class_bound (a : ℕ) (hab : A ≤ B) (hm : 0 < m) (hn : 1 < scale A B m) :
    ((primes A B m a).card:ℝ) ≤
      1764 * ((B:ℝ)-A) / ((m.totient:ℝ)*Real.log (scale A B m)) := by
  rw [le_div_iff₀ (mul_pos (Nat.cast_pos.mpr (Nat.totient_pos.mpr hm)) (Real.log_pos hn)),
    ← mul_assoc]
  exact bound a hab hm hn.le

end BPSW.PrimeUpper

#check @BPSW.PrimeUpper.threshold
#check @BPSW.PrimeUpper.residue
#check @BPSW.PrimeUpper.main_bound
#check @BPSW.PrimeUpper.bound
#check @BPSW.PrimeUpper.class_bound
#print axioms BPSW.PrimeUpper.threshold
#print axioms BPSW.PrimeUpper.residue
#print axioms BPSW.PrimeUpper.main_bound
#print axioms BPSW.PrimeUpper.bound
#print axioms BPSW.PrimeUpper.class_bound
