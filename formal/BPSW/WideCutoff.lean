import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Data.Nat.Find
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000

namespace BPSW.WideCutoff

private theorem square_conductor {m₀ b q : ℕ} (hm : m₀ ≤ 5*b) (hq : q ≤ b^64)
    (hN : 2^12*b^2560 ≤ 2^m₀) : q^2 ≤ 2^(b/4+1) := by
  have hb : b^128 ≤ 2^(b/4+1) := by
    apply (Nat.pow_le_pow_iff_left (by decide : (20 : ℕ) ≠ 0)).mp
    rw [← pow_mul, ← pow_mul]
    calc
      _ = b^2560 := rfl
      _ ≤ 2^12*b^2560 := Nat.le_mul_of_pos_left _ (by decide)
      _ ≤ 2^m₀ := hN
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  calc
    _ ≤ (b^64)^2 := Nat.pow_le_pow_left hq _
    _ = b^128 := by rw [← pow_mul]
    _ ≤ _ := hb

theorem exists_index {m₀ b q : ℕ} {T : ℝ} (hb : 64 ≤ b) (hm : m₀ ≤ 5*b)
    (hq : 1 ≤ q) (hq' : q ≤ b^64) (hN : 2^12*b^2560 ≤ 2^m₀)
    (hT : 0 ≤ T) (ht : T+3 ≤ (2 : ℝ)^(2*b+3)) :
    ∃ m : ℕ, m₀ ≤ m ∧ m ≤ 5*b ∧ ((q : ℝ)*(T+3))^2 ≤ (2 : ℝ)^m ∧
      (m₀ < m → (2 : ℝ)^m ≤ T^3) := by
  classical
  let Y : ℝ := (q : ℝ)*(T+3)
  let P (m : ℕ) := m₀ ≤ m ∧ Y^2 ≤ (2 : ℝ)^m
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hq₀ : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hqPow : (q : ℝ)^2 ≤ (2 : ℝ)^(b/4+1) := by exact_mod_cast square_conductor hm hq' hN
  have hT₃ : 0 ≤ T+3 := by linarith only [hT]
  have hcap : Y^2 ≤ (2 : ℝ)^(5*b) := calc
    _ = (q : ℝ)^2*(T+3)^2 := by dsimp only [Y]; rw [mul_pow]
    _ ≤ (2 : ℝ)^(b/4+1)*((2 : ℝ)^(2*b+3))^2 :=
      mul_le_mul hqPow (pow_le_pow_left₀ hT₃ ht _) (sq_nonneg _) (by positivity)
    _ = (2 : ℝ)^((b/4+1)+(2*b+3)*2) := by rw [← pow_mul, ← pow_add]
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
  have he : ∃ m, P m := ⟨5*b, hm, hcap⟩
  let m := Nat.find he
  obtain ⟨hm₀, hY⟩ : P m := Nat.find_spec he
  refine ⟨m, hm₀, Nat.find_min' he (show P (5*b) from ⟨hm, hcap⟩), hY, ?_⟩
  intro hgt
  have hprev : (2 : ℝ)^(m-1) < Y^2 := by
    apply lt_of_not_ge
    intro h
    exact (Nat.find_min he (show m-1 < m by omega)) ⟨by omega, h⟩
  have hpow : (2 : ℝ)^m ≤ 2*Y^2 := calc
    _ = 2*(2 : ℝ)^(m-1) := by
      have h := pow_succ' (2 : ℝ) (m-1)
      rwa [show m-1+1 = m by omega] at h
    _ ≤ _ := mul_le_mul_of_nonneg_left hprev.le (by norm_num)
  have hbig : 16*(q : ℝ)^2 < T := by
    apply lt_of_not_ge
    intro hsmall
    have hq₂ : (1 : ℝ) ≤ (q : ℝ)^2 := one_le_pow₀ hqR
    have hTsmall : T+3 ≤ 19*(q : ℝ)^2 := by linarith only [hsmall, hq₂]
    have hSix : (q : ℝ)^6 ≤ (b : ℝ)^2560 := by
      exact_mod_cast (calc
        q^6 ≤ (b^64)^6 := Nat.pow_le_pow_left hq' _
        _ = b^(64*6) := by rw [pow_mul]
        _ ≤ b^2560 := Nat.pow_le_pow_right (by omega) (by decide : 64*6 ≤ 2560))
    have hY₀ : Y^2 ≤ (2 : ℝ)^m₀ := calc
      _ ≤ ((q : ℝ)*(19*(q : ℝ)^2))^2 :=
        pow_le_pow_left₀ (mul_nonneg hq₀ hT₃) (mul_le_mul_of_nonneg_left hTsmall hq₀) 2
      _ = 361*(q : ℝ)^6 := by ring
      _ ≤ (2 : ℝ)^12*(b : ℝ)^2560 := mul_le_mul (by norm_num) hSix (by positivity) (by positivity)
      _ ≤ _ := by exact_mod_cast hN
    exact (Nat.find_min he hgt) ⟨le_rfl, hY₀⟩
  have hT₂ : T+3 ≤ 2*T := by
    have hq₂ : (1 : ℝ) ≤ (q : ℝ)^2 := one_le_pow₀ hqR
    linarith only [hbig, hq₂]
  calc
    _ ≤ 2*Y^2 := hpow
    _ ≤ 2*((q : ℝ)*(2*T))^2 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (mul_nonneg hq₀ hT₃) (mul_le_mul_of_nonneg_left hT₂ hq₀) 2) (by norm_num)
    _ = (8*(q : ℝ)^2)*T^2 := by ring
    _ ≤ T^3 := by
      rw [show T^3 = T*T^2 by ring]
      have h₈ : 8*(q : ℝ)^2 ≤ T := by linarith only [hbig, sq_nonneg (q : ℝ)]
      exact mul_le_mul_of_nonneg_right h₈ (sq_nonneg T)

end BPSW.WideCutoff

#check @BPSW.WideCutoff.exists_index
#print axioms BPSW.WideCutoff.exists_index
