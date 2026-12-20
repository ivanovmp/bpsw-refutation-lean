import BPSW.SieveLow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option Elab.async false
set_option maxHeartbeats 600000

namespace BPSW.SieveLowCost

theorem bound {u H K : ℝ} {m R v : ℕ} (hu : 0 < u) (_hh : 0 < H) (hk : 0 < K)
    (ha : 0 < SieveLandau.scale R)
    (h1 : Real.exp 1 * (((m+1 : ℕ) : ℝ) / u) ≤ (SieveLandau.scale R / 400) / 2)
    (h2 : 16*v ≤ m) (h3 : 16*(v : ℝ) ≤ (m : ℝ) * (H/(2*u+H))^2) :
    SieveLow.cost u H K m R ≤
      (2*K*((m+1+1 : ℕ) : ℝ)/(SieveLandau.scale R/400) + 4*Real.exp 1*u*(11/10)) /
        (2 : ℝ)^(16*v) := by
  let a := SieveLandau.scale R / 400
  let d := m+1
  let E := Real.exp 1
  let q := 16*v
  let A := 2*K*((d+1 : ℕ) : ℝ)/a
  let B := 4*E*u*(11/10)
  have ha0 : 0 < a := div_pos ha (by norm_num)
  have hE : 0 < E := Real.exp_pos _
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hq : q ≤ d := h2.trans (Nat.le_succ m)
  have hq' : (q : ℝ) ≤ (m : ℝ) * (H/(2*u+H))^2 := by
    simpa only [q, Nat.cast_mul, Nat.cast_ofNat] using h3
  have hRatio : (E/u*(d : ℝ))/a ≤ 1/2 := by
    apply (div_le_iff₀ ha0).2
    calc
      _ = E * ((d : ℝ)/u) := by ring
      _ ≤ a/2 := h1
      _ = _ := by ring
  have hPower : ((E/u*(d : ℝ))/a)^d ≤ 1/(2 : ℝ)^q := by
    calc
      _ ≤ (1/2 : ℝ)^d := pow_le_pow_left₀ (by positivity) hRatio _
      _ = 1/(2 : ℝ)^d := one_div_pow ..
      _ ≤ _ := one_div_le_one_div_of_le (by positivity)
        (pow_le_pow_right₀ (by norm_num) hq)
  have hFactorial : (d.factorial : ℝ) ≤ (d : ℝ)^d := by exact_mod_cast Nat.factorial_le_pow d
  have hMain : (E/u)^d * (((d+1).factorial : ℝ)*(2*K)/a^(d+1)) ≤ A/(2 : ℝ)^q := by
    calc
      _ = A * (((d.factorial : ℝ)*(E/u)^d) / a^d) := by
        dsimp only [A]
        rw [Nat.factorial_succ, Nat.cast_mul, pow_succ a d]
        field_simp
      _ ≤ A * (((d : ℝ)^d*(E/u)^d)/a^d) := by
        exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right hFactorial (by positivity)) (by positivity)) hA
      _ = A * ((E/u*(d : ℝ))/a)^d := by
        rw [div_pow (E/u*(d : ℝ)) a, mul_pow (E/u) (d : ℝ) d, mul_comm ((E/u)^d)]
      _ ≤ A * (1/(2 : ℝ)^q) := mul_le_mul_of_nonneg_left hPower hA
      _ = _ := mul_one_div _ _
  have hE2 : (2 : ℝ) ≤ E := by
    have h := Real.add_one_le_exp (1 : ℝ)
    norm_num at h
    exact h
  have hExp : Real.exp (-(m : ℝ) * (H/(2*u+H))^2) ≤ 1/(2 : ℝ)^q := by
    calc
      _ ≤ Real.exp (-(q : ℝ)) := Real.exp_le_exp.mpr (by linarith only [hq'])
      _ = 1/E^q := by rw [Real.exp_neg, ← Real.exp_nat_mul, mul_one, one_div]
      _ ≤ _ := one_div_le_one_div_of_le (by positivity)
        (pow_le_pow_left₀ (by norm_num) hE2 _)
  have hTail : 4*E*u*Real.exp (-(m : ℝ) * (H/(2*u+H))^2)*(11/10) ≤ B/(2 : ℝ)^q := by
    calc
      _ = B * Real.exp (-(m : ℝ) * (H/(2*u+H))^2) := by dsimp only [B]; ring
      _ ≤ B * (1/(2 : ℝ)^q) := mul_le_mul_of_nonneg_left hExp hB
      _ = _ := mul_one_div _ _
  change (E/u)^d * (((d+1).factorial : ℝ)*(2*K)/a^(d+1)) +
    4*E*u*Real.exp (-(m : ℝ) * (H/(2*u+H))^2)*(11/10) ≤ (A+B)/(2 : ℝ)^q
  rw [add_div]
  exact add_le_add hMain hTail

end BPSW.SieveLowCost

#check @BPSW.SieveLowCost.bound
#print axioms BPSW.SieveLowCost.bound
