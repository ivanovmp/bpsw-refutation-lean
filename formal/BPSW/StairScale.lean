import Mathlib.Data.Nat.Log
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option Elab.async false
set_option maxHeartbeats 650000

open Filter

namespace BPSW.StairScale

private theorem square_le (n : ℕ) (hn : 4 ≤ n) : n^2 ≤ 2^n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    have hlin : 2*n+1 ≤ 4*n := by omega
    have hmul : 4*n ≤ n*n := Nat.mul_le_mul_right _ hn
    calc
      _ ≤ n^2*2 := by nlinarith only [hlin.trans hmul]
      _ ≤ 2^n*2 := Nat.mul_le_mul_right _ ih
      _ = _ := (pow_succ 2 n).symm

theorem bounds {b k d : ℕ} (hd : 8 ≤ d) (_hk : 1 ≤ k) (hbk : b ≤ 2*d*k)
    (hb : 2^(16*d) ≤ b) :
    let q := 2*Nat.log 2 b+2
    let Q := 2^q
    q ≤ k ∧ b^2 ≤ Q ∧ Q ≤ 4*b^2 ∧ Q^2 ≤ 2^k := by
  let l := Nat.log 2 b
  let q := 2*l+2
  let Q : ℕ := 2^q
  change q ≤ k ∧ b^2 ≤ Q ∧ Q ≤ 4*b^2 ∧ Q^2 ≤ 2^k
  have hb0 : 0 < b := (Nat.pow_pos (by decide : 0 < (2:ℕ))).trans_le hb
  have hL : 16*d ≤ l := Nat.le_log_of_pow_le (by decide) hb
  have hpow : (2:ℕ)^l ≤ b := Nat.pow_log_le_self 2 hb0.ne'
  have hb' : b < (2:ℕ)^(l+1) := Nat.lt_pow_succ_log_self (by decide) b
  have hlin : 2*d*(4*l+4) ≤ (2:ℕ)^l := calc
    _ = (8*d)*(l+1) := by ring
    _ ≤ (8*d)*(2*l) := Nat.mul_le_mul_left _ (by omega)
    _ = (16*d)*l := by ring
    _ ≤ l*l := Nat.mul_le_mul_right _ hL
    _ = l^2 := by rw [pow_two]
    _ ≤ _ := square_le l (by omega)
  have hkBig : 4*l+4 ≤ k :=
    Nat.le_of_mul_le_mul_left (hlin.trans (hpow.trans hbk)) (by omega)
  have hq2 : q*2 ≤ k := by unfold q; omega
  refine ⟨by omega, ?_, ?_, ?_⟩
  · calc
      _ ≤ ((2:ℕ)^(l+1))^2 := Nat.pow_le_pow_left hb'.le _
      _ = Q := by
        change ((2:ℕ)^(l+1))^2 = (2:ℕ)^(2*l+2)
        rw [← pow_mul, show (l+1)*2 = 2*l+2 by omega]
  · calc
      _ = 4*((2:ℕ)^l)^2 := by
        change (2:ℕ)^(2*l+2) = 4*((2:ℕ)^l)^2
        rw [← pow_mul, show 2*l+2 = 2+l*2 by omega, pow_add, show (2:ℕ)^2 = 4 by decide]
      _ ≤ _ := Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hpow _)
  · change ((2:ℕ)^q)^2 ≤ 2^k
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) hq2

theorem eventual {d : ℕ} (hd : 8 ≤ d) :
    ∀ᶠ b : ℕ in atTop, ∀ {k : ℕ}, 1 ≤ k → b ≤ 2*d*k →
      let q := 2*Nat.log 2 b+2
      let Q := 2^q
      q ≤ k ∧ b^2 ≤ Q ∧ Q ≤ 4*b^2 ∧ Q^2 ≤ 2^k := by
  filter_upwards [eventually_ge_atTop ((2:ℕ)^(16*d))] with b hb
  intro k hk hbk
  exact bounds hd hk hbk hb

end BPSW.StairScale

#check @BPSW.StairScale.bounds
#check @BPSW.StairScale.eventual
#print axioms BPSW.StairScale.bounds
#print axioms BPSW.StairScale.eventual
