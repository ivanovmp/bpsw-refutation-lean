import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Data.Nat.Find
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000

namespace BPSW.DyadDigit

theorem exists_index {N q k : ℕ} {T : ℝ} (hN : 6^200 ≤ N) (hq : 1 ≤ q)
    (hqN : q^40 ≤ N) (ht : 0 ≤ T) (ht' : (N : ℝ) ≤ T^3)
    (hk : T^6 ≤ (N : ℝ)^k) :
    ∃ d : ℕ, 1 ≤ d ∧ d ≤ k ∧ T*(q : ℝ)^d < (N : ℝ)^d ∧
      (N : ℝ)^(8*d) ≤ T^33 ∧ (6 : ℝ)^(40*d) ≤ T := by
  classical
  let B : ℝ := N
  let Q : ℝ := q
  have hN₂ : 2 ≤ N := (by decide : 2 ≤ (6 : ℕ)^200).trans hN
  have hB : 1 < B := by unfold B; exact_mod_cast (show 1 < N by omega)
  have hB₀ : 0 < B := zero_lt_one.trans hB
  have hQ : 1 ≤ Q := by unfold Q; exact_mod_cast hq
  have hQ₀ : 0 ≤ Q := zero_le_one.trans hQ
  have hqB : Q^40 ≤ B := by unfold Q B; exact_mod_cast hqN
  have hT : 1 < T := by
    apply (pow_lt_pow_iff_left₀ (by norm_num) ht (by decide : (3 : ℕ) ≠ 0)).mp
    rw [one_pow]
    exact hB.trans_le ht'
  have hk₀ : 1 ≤ k := by
    by_contra! h
    have hz : k = 0 := by omega
    rw [hz, pow_zero] at hk
    have hh := pow_lt_pow_left₀ hT (by norm_num) (by decide : (6 : ℕ) ≠ 0)
    exact (not_lt_of_ge hk) (by simpa only [one_pow] using hh)
  have hfreq : T*Q^k < B^k := by
    apply (pow_lt_pow_iff_left₀ (mul_nonneg ht (pow_nonneg hQ₀ _)) (pow_nonneg hB₀.le _)
      (by decide : (120 : ℕ) ≠ 0)).mp
    calc
      _ = (T^6)^20*(Q^40)^(3*k) := by
        rw [mul_pow, ← pow_mul T 6 20, ← pow_mul Q k 120, ← pow_mul Q 40 (3*k)]
        congr 2
        omega
      _ ≤ (B^k)^20*B^(3*k) :=
        mul_le_mul (pow_le_pow_left₀ (pow_nonneg ht _) hk _)
          (pow_le_pow_left₀ (pow_nonneg hQ₀ _) hqB _) (by positivity) (by positivity)
      _ = B^(23*k) := by rw [← pow_mul, ← pow_add]; congr 1; omega
      _ < B^(k*120) := pow_lt_pow_right₀ hB (by omega)
      _ = _ := pow_mul _ _ _
  let P (d : ℕ) := 1 ≤ d ∧ T*Q^d < B^d
  have he : ∃ d, P d := ⟨k, hk₀, hfreq⟩
  let d := Nat.find he
  obtain ⟨hd, hdP⟩ : P d := Nat.find_spec he
  have hprev : B^(d-1) ≤ T*Q^(d-1) := by
    by_cases h : d=1
    · simpa only [h, Nat.sub_self, pow_zero, mul_one] using hT.le
    · apply le_of_not_gt
      intro h'
      exact (Nat.find_min he (show d-1 < d by omega)) ⟨by omega, h'⟩
  have h40 : B^(40*(d-1)) ≤ T^40*B^(d-1) := calc
    _ = (B^(d-1))^40 := by rw [← pow_mul, mul_comm 40 (d-1)]
    _ ≤ (T*Q^(d-1))^40 := pow_le_pow_left₀ (pow_nonneg hB₀.le _) hprev _
    _ = T^40*(Q^40)^(d-1) := by
      rw [mul_pow, ← pow_mul Q (d-1) 40, ← pow_mul Q 40 (d-1), mul_comm 40 (d-1)]
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (pow_nonneg hQ₀ _) hqB _) (pow_nonneg ht _)
  have h39 : B^(39*(d-1)) ≤ T^40 := by
    apply (mul_le_mul_iff_right₀ (pow_pos hB₀ (d-1))).mp
    rw [← pow_add, show (d-1)+39*(d-1) = 40*(d-1) by omega]
    simpa only [mul_comm (T^40) (B^(d-1))] using h40
  have h39d : B^(39*d) ≤ T^157 := calc
    _ = B^(39*(d-1))*B^39 := by rw [← pow_add]; congr 1; omega
    _ ≤ T^40*(T^3)^39 := mul_le_mul h39 (pow_le_pow_left₀ hB₀.le ht' _)
      (by positivity) (by positivity)
    _ = _ := by rw [← pow_mul, ← pow_add]
  have h8d : B^(8*d) ≤ T^33 := by
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : (39 : ℕ) ≠ 0)).mp
    calc
      _ = (B^(39*d))^8 := by rw [← pow_mul, ← pow_mul]; congr 1; omega
      _ ≤ (T^157)^8 := pow_le_pow_left₀ (pow_nonneg hB₀.le _) h39d _
      _ ≤ _ := by
        rw [← pow_mul, ← pow_mul]
        exact pow_le_pow_right₀ hT.le (by decide : 157*8 ≤ 33*39)
  have h6 : (6 : ℝ)^(40*d) ≤ T := by
    have hN' : (6 : ℝ)^200 ≤ B := by unfold B; exact_mod_cast hN
    apply (pow_le_pow_iff_left₀ (by positivity) ht (by decide : (40 : ℕ) ≠ 0)).mp
    calc
      _ = ((6 : ℝ)^200)^(8*d) := by rw [← pow_mul, ← pow_mul]; congr 1; omega
      _ ≤ B^(8*d) := pow_le_pow_left₀ (by positivity) hN' _
      _ ≤ T^33 := h8d
      _ ≤ _ := pow_le_pow_right₀ hT.le (by decide : 33 ≤ 40)
  exact ⟨d, hd, Nat.find_min' he (show P k from ⟨hk₀, hfreq⟩), hdP, h8d, h6⟩

end BPSW.DyadDigit

#check @BPSW.DyadDigit.exists_index
#print axioms BPSW.DyadDigit.exists_index
