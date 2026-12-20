import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Ring

set_option Elab.async false
set_option maxHeartbeats 850000

namespace BPSW.RareExponent

def E (b y K : ℕ) : ℕ :=
  let lam := Nat.log 2 b+1
  let kap := Nat.log 2 K+1
  let J := b/(y+1)
  9+289*lam+(704*lam+K*(lam+kap)+1)*J+b%(y+1)

theorem bound {b y K J P : ℕ} (hJ : J = b/(y+1)) (hP : P = 100*(b+1)) :
    4*P*b^(288+704*J)*(K*J).factorial*2^(J+b%(y+1)) ≤ 2^E b y K := by
  let lam := Nat.log 2 b+1
  let kap := Nat.log 2 K+1
  have hb : b < (2:ℕ)^lam := Nat.lt_pow_succ_log_self (by decide) b
  have hK : K < (2:ℕ)^kap := Nat.lt_pow_succ_log_self (by decide) K
  have hJb : J ≤ b := by rw [hJ]; exact Nat.div_le_self _ _
  have hP' : 4*P ≤ (2:ℕ)^(9+lam) := calc
    _ = 400*(b+1) := by rw [hP]; ring
    _ ≤ (2:ℕ)^9 * (2:ℕ)^lam := Nat.mul_le_mul (by decide) hb
    _ = _ := (pow_add _ _ _).symm
  have hKJ : K*J ≤ (2:ℕ)^(lam+kap) := calc
    _ ≤ (2:ℕ)^kap * (2:ℕ)^lam := Nat.mul_le_mul hK.le (hJb.trans hb.le)
    _ = _ := by rw [← pow_add, Nat.add_comm kap lam]
  have hfac : (K*J).factorial ≤ (2:ℕ)^(K*(lam+kap)*J) := calc
    _ ≤ (K*J)^(K*J) := Nat.factorial_le_pow _
    _ ≤ ((2:ℕ)^(lam+kap))^(K*J) := Nat.pow_le_pow_left hKJ _
    _ = (2:ℕ)^((lam+kap)*(K*J)) := (pow_mul _ _ _).symm
    _ = _ := by congr 1; ring
  calc
    _ ≤ (2:ℕ)^(9+lam)*((2:ℕ)^lam)^(288+704*J)*(2:ℕ)^(K*(lam+kap)*J)*2^(J+b%(y+1)) :=
      Nat.mul_le_mul_right _
        (Nat.mul_le_mul (Nat.mul_le_mul hP' (Nat.pow_le_pow_left hb.le _)) hfac)
    _ = _ := by
      unfold E
      rw [← hJ]
      change _ = (2:ℕ)^(9+289*lam+(704*lam+K*(lam+kap)+1)*J+b%(y+1))
      simp only [← pow_mul, ← pow_add]
      congr 1
      ring

end BPSW.RareExponent

#check @BPSW.RareExponent.E
#check @BPSW.RareExponent.bound
#print axioms BPSW.RareExponent.bound