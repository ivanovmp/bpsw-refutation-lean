import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000

namespace BPSW.DyadFibreCost

noncomputable def cost (N q U d : ℕ) (T : ℝ) : ℝ :=
  (3 : ℝ)^d * (N : ℝ)^d / (((q : ℝ)*U)^d * T)

private theorem power {N q U d : ℕ} {T : ℝ} (hN : 1 ≤ N) (hq : 1 ≤ q) (hu : 1 ≤ U)
    (ht : 0 < T) (hN' : (N : ℝ) ≤ T^3) (hl : N^4 < (2*q*U)^5)
    (hd : (N : ℝ)^(8*d) ≤ T^33) (hs : (6 : ℝ)^(40*d) ≤ T) :
    (cost N q U d T)^40 ≤ 1/(N : ℝ)^2 := by
  let B : ℝ := N
  let A : ℝ := (q : ℝ)*U
  have hB₀ : 0 < B := by unfold B; exact_mod_cast (show 0 < N from hN)
  have hq₀ : (0 : ℝ) < q := by exact_mod_cast (show 0 < q from hq)
  have hU₀ : (0 : ℝ) < U := by exact_mod_cast (show 0 < U from hu)
  have hA₀ : 0 < A := mul_pos hq₀ hU₀
  have hlR : B^4 ≤ (2*A)^5 := by
    have h : (N : ℝ)^4 < (2*(q : ℝ)*U)^5 := by exact_mod_cast hl
    simpa only [B, A, mul_assoc] using h.le
  have hlarge : B^(32*d) ≤ (2*A)^(40*d) := calc
    _ = (B^4)^(8*d) := by rw [← pow_mul]; congr 1; omega
    _ ≤ ((2*A)^5)^(8*d) := pow_le_pow_left₀ (pow_nonneg hB₀.le _) hlR _
    _ = _ := by rw [← pow_mul]; congr 1; omega
  have hnum : (3 : ℝ)^(40*d)*B^(40*d) ≤ ((6 : ℝ)^(40*d)*B^(8*d))*A^(40*d) := calc
    _ = ((3 : ℝ)^(40*d)*B^(8*d))*B^(32*d) := by
      rw [mul_assoc, ← pow_add]
      congr 2
      omega
    _ ≤ ((3 : ℝ)^(40*d)*B^(8*d))*(2*A)^(40*d) :=
      mul_le_mul_of_nonneg_left hlarge (by positivity)
    _ = _ := by
      rw [mul_pow (2 : ℝ) A, show (6 : ℝ) = 3*2 by norm_num, mul_pow (3 : ℝ) 2]
      ring
  calc
    _ = ((3 : ℝ)^(40*d)*B^(40*d))/(A^(40*d)*T^40) := by
      change ((3 : ℝ)^d*B^d/(A^d*T))^40 = _
      rw [div_pow, mul_pow, mul_pow]
      simp only [← pow_mul, mul_comm d 40]
    _ ≤ ((6 : ℝ)^(40*d)*B^(8*d))/T^40 := by
      apply (div_le_div_iff₀ (by positivity) (pow_pos ht _)).2
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hnum (pow_nonneg ht.le 40)
    _ ≤ (T*T^33)/T^40 := div_le_div_of_nonneg_right
      (mul_le_mul hs hd (by positivity) ht.le) (pow_nonneg ht.le _)
    _ = 1/T^6 := by
      rw [show T*T^33 = T^34 from (pow_succ' T 33).symm, show T^40 = T^34*T^6 by rw [← pow_add],
        ← div_div, div_self (pow_ne_zero _ ht.ne')]
    _ ≤ _ := one_div_le_one_div_of_le (pow_pos hB₀ _) (by
      rw [show T^6 = (T^3)^2 by rw [← pow_mul]]
      exact pow_le_pow_left₀ hB₀.le hN' _)

theorem bound {N q U d S : ℕ} {T : ℝ} (hN : 1 ≤ N) (hq : 1 ≤ q) (hu : 1 ≤ U)
    (ht : 0 < T) (hN' : (N : ℝ) ≤ T^3) (hl : N^4 < (2*q*U)^5)
    (hd : (N : ℝ)^(8*d) ≤ T^33) (hs : (6 : ℝ)^(40*d) ≤ T)
    (hc : (S : ℝ) ≤ 1+N*cost N q U d T) :
    S^20 ≤ 2^20*N^19 := by
  let B : ℝ := N
  let x := cost N q U d T
  have hB : 1 ≤ B := by unfold B; exact_mod_cast hN
  have hB₀ : 0 < B := zero_lt_one.trans_le hB
  have hx₀ : 0 ≤ x := by unfold x cost; positivity
  have hx : x^20 ≤ 1/B := by
    apply (pow_le_pow_iff_left₀ (pow_nonneg hx₀ _) (by positivity) (by decide : (2 : ℕ) ≠ 0)).mp
    rw [← pow_mul, one_div_pow]
    exact power hN hq hu ht hN' hl hd hs
  have hBx : (B*x)^20 ≤ B^19 := calc
    _ = B^20*x^20 := mul_pow _ _ _
    _ ≤ B^20*(1/B) := mul_le_mul_of_nonneg_left hx (by positivity)
    _ = _ := by
      rw [mul_one_div, show B^20 = B^19*B from pow_succ B 19, mul_div_cancel_right₀ _ hB₀.ne']
  let Y := max 1 (B*x)
  have hY : Y^20 ≤ B^19 := by
    rcases le_total (1 : ℝ) (B*x) with h | h
    · simpa only [Y, max_eq_right h] using hBx
    · rw [show Y = 1 from max_eq_left h, one_pow]
      exact one_le_pow₀ hB
  have hSY : (S : ℝ) ≤ 2*Y := hc.trans (by
    rw [two_mul]
    exact add_le_add (le_max_left _ _) (le_max_right _ _))
  have hSR : (S : ℝ)^20 ≤ (2 : ℝ)^20*B^19 := calc
    _ ≤ (2*Y)^20 := pow_le_pow_left₀ (Nat.cast_nonneg _) hSY _
    _ = (2 : ℝ)^20*Y^20 := mul_pow _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hY (by positivity)
  unfold B at hSR
  exact_mod_cast hSR

end BPSW.DyadFibreCost

#check @BPSW.DyadFibreCost.bound
#print axioms BPSW.DyadFibreCost.bound
