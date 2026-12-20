import BPSW.MinorPower
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000

namespace BPSW.MinorBudget

theorem price {b n k : ℕ} (_hb : 1 ≤ b) (hn : 32 ≤ n)
    (hbn : b ≤ 2^(2*n)) (hk : 512*n^2 ≤ k) :
    ((2:ℝ)^(80*n^2) * (512 * 2^(n^2) / 2^(k/2)) + 2^(5*n+21) / 2^(80*n^2)) *
      2^(6*n^2) * (b:ℝ)^(26*n) ≤ 1 := by
  let A : ℝ := (2:ℝ)^(80*n^2) * (512 * 2^(n^2) / 2^(k/2))
  let B : ℝ := (2:ℝ)^(5*n+21) / 2^(80*n^2)
  let F : ℝ := (2:ℝ)^(6*n^2)
  let S : ℝ := (2:ℝ)^(52*n^2)
  have hp : (b:ℝ)^(26*n) ≤ S := by
    calc
      _ ≤ ((2:ℝ)^(2*n))^(26*n) := pow_le_pow_left₀ (by positivity) (by exact_mod_cast hbn) _
      _ = _ := by
        unfold S
        rw [← pow_mul, show (2*n)*(26*n) = 52*n^2 by ring]
  have hhalf : 256*n^2 ≤ k/2 := by
    apply (Nat.le_div_iff_mul_le (by decide : 0 < (2:ℕ))).mpr
    simpa only [show 256*n^2*2 = 512*n^2 by ring] using hk
  have hn₂ : n ≤ n^2 := by
    rw [pow_two]
    exact (mul_one n).symm.trans_le (Nat.mul_le_mul_left n (by omega))
  have hA : A*F*S ≤ 1 / 2 := by
    have he : A*F*S = (2:ℝ)^(139*n^2+9) / 2^(k/2) := by
      calc
        _ = ((2:ℝ)^(80*n^2) * 2^9 * 2^(n^2) * 2^(6*n^2) * 2^(52*n^2))/2^(k/2) := by
          unfold A F S
          rw [show (512:ℝ) = (2:ℝ)^9 by norm_num]
          simp only [div_eq_mul_inv]
          ring
        _ = _ := by
          rw [← pow_add, ← pow_add, ← pow_add, ← pow_add,
            show 80*n^2+9+n^2+6*n^2+52*n^2 = 139*n^2+9 by ring]
    rw [he]
    apply (div_le_div_iff₀ (pow_pos (by norm_num : 0 < (2:ℝ)) _) (by norm_num)).mpr
    rw [one_mul, ← pow_succ]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hB : B*F*S ≤ 1 / 2 := by
    have he : B*F*S = (2:ℝ)^(58*n^2+5*n+21) / 2^(80*n^2) := by
      calc
        _ = ((2:ℝ)^(5*n+21) * 2^(6*n^2) * 2^(52*n^2))/2^(80*n^2) := by
          unfold B F S
          simp only [div_eq_mul_inv]
          ring
        _ = _ := by
          rw [← pow_add, ← pow_add, show 5*n+21+6*n^2+52*n^2 = 58*n^2+5*n+21 by ring]
    rw [he]
    apply (div_le_div_iff₀ (pow_pos (by norm_num : 0 < (2:ℝ)) _) (by norm_num)).mpr
    rw [one_mul, ← pow_succ]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  calc
    _ ≤ (A+B)*F*S := mul_le_mul_of_nonneg_left hp (by unfold A B F; positivity)
    _ = A*F*S + B*F*S := by ring
    _ ≤ 1/2 + 1/2 := add_le_add hA hB
    _ = _ := by norm_num

private theorem seven_le (j : ℕ) (hj : 5 ≤ j) : 7*j ≤ 2*(2:ℕ)^j := by
  induction j, hj using Nat.le_induction with
  | base => decide
  | succ j hj ih =>
      rw [pow_succ, ← mul_assoc]
      exact (show 7*(j+1) ≤ (7*j)*2 by omega).trans (Nat.mul_le_mul_right 2 ih)

theorem base {b : ℕ} (hb : 2^28 ≤ b) :
    32 ≤ MinorPower.n b ∧ b ≤ 2^(2*MinorPower.n b) := by
  have hlog : 28 ≤ MinorPower.log b := Nat.le_log_of_pow_le (by decide : 1 < 2) hb
  have hj : 5 ≤ MinorPower.j b := by unfold MinorPower.j; omega
  have hsize := MinorPower.sizes ((by decide : (2:ℕ)^14 ≤ 2^28).trans hb)
  obtain ⟨_, _, _, _, _, _, _, _, hle⟩ := hsize
  have hb' : b < (2:ℕ)^(MinorPower.log b+1) := Nat.lt_pow_succ_log_self (by decide) b
  refine ⟨?_, hb'.le.trans (Nat.pow_le_pow_right (by decide) (hle.trans (seven_le _ hj)))⟩
  change (2:ℕ)^5 ≤ 2^MinorPower.j b
  exact Nat.pow_le_pow_right (by decide) hj

end BPSW.MinorBudget

#check @BPSW.MinorBudget.price
#check @BPSW.MinorBudget.base
#print axioms BPSW.MinorBudget.price
#print axioms BPSW.MinorBudget.base
