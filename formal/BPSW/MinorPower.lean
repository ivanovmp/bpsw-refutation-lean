import Mathlib.Data.Nat.Log
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Tactic.Ring

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000

namespace BPSW.MinorPower

def log (b : ℕ) := Nat.log 2 b

def M (b : ℕ) := 2^(log b/100+1)

def j (b : ℕ) := log b/7+1

def n (b : ℕ) := 2^(j b)

private theorem log_lower {b : ℕ} (hb : 2^14 ≤ b) : 14 ≤ log b :=
  Nat.le_log_of_pow_le (by decide : 1 < 2) hb

private theorem rounded {b a : ℕ} (hb : 2^14 ≤ b) (ha : 2 ≤ a) :
    2 ≤ 2^(log b/a+1) ∧ 2^(log b/a+1) ≤ b ∧
      b < (2^(log b/a+1))^a ∧ (2^(log b/a+1))^a ≤ 2^a*b ∧
      log b+1 ≤ (log b/a+1)*a := by
  let l := log b
  let q := l/a
  have hl : 14 ≤ l := log_lower hb
  have ha₀ : 0 < a := by omega
  have hb₀ : b ≠ 0 := ((by decide : 0 < (2 : ℕ)^14).trans_le hb).ne'
  have hbLo : 2^l ≤ b := Nat.pow_log_le_self 2 hb₀
  have hbHi : b < 2^(l+1) := Nat.lt_pow_succ_log_self (by decide) b
  have hq : q*a ≤ l := Nat.div_mul_le_self l a
  have hq₁ : q+1 ≤ l := by
    have h := (Nat.mul_le_mul_left q ha).trans hq
    rw [mul_comm q 2] at h
    omega
  have hup : l+1 ≤ (q+1)*a := (Nat.div_lt_iff_lt_mul ha₀).mp (Nat.lt_succ_self q)
  have hlo : (q+1)*a ≤ a+l := by rw [Nat.add_mul, one_mul]; omega
  refine ⟨?_, ?_, ?_, ?_, hup⟩
  · exact (show (2 : ℕ)^1 ≤ 2^(q+1) from Nat.pow_le_pow_right (by decide) (Nat.succ_pos q))
  · exact (Nat.pow_le_pow_right (by decide) hq₁).trans hbLo
  · exact hbHi.trans_le ((Nat.pow_le_pow_right (by decide) hup).trans_eq (pow_mul _ _ _))
  · calc
      _ = 2^((q+1)*a) := (pow_mul _ _ _).symm
      _ ≤ 2^(a+l) := Nat.pow_le_pow_right (by decide) hlo
      _ = 2^a*2^l := pow_add _ _ _
      _ ≤ _ := Nat.mul_le_mul_left _ hbLo

theorem sizes {b : ℕ} (hb : 2^14 ≤ b) :
    2 ≤ M b ∧ M b ≤ b ∧ b < (M b)^100 ∧ (M b)^100 ≤ 2^100*b ∧
      4 ≤ n b ∧ n b ≤ b ∧ b < (n b)^7 ∧ (n b)^7 ≤ 2^7*b ∧ log b+1 ≤ 7*j b := by
  obtain ⟨hM₀, hM, hM₁, hM₂, _⟩ := rounded hb (by decide : 2 ≤ 100)
  obtain ⟨_, hn, hn₁, hn₂, hj⟩ := rounded hb (by decide : 2 ≤ 7)
  have hj₂ : 2 ≤ j b := by
    have hh : 2 ≤ log b/7 := (Nat.le_div_iff_mul_le (by decide : 0 < (7 : ℕ))).2 (log_lower hb)
    unfold j
    omega
  have hn₀ : 4 ≤ n b := (show (2 : ℕ)^2 ≤ 2^(j b) from Nat.pow_le_pow_right (by decide) hj₂)
  exact ⟨hM₀, hM, hM₁, hM₂, hn₀, hn, hn₁, hn₂, by simpa only [j, mul_comm 7] using hj⟩

theorem dominates {J b R : ℕ} (hb : 2^14 ≤ b) (hR : R^8 ≤ J^8*b)
    (hJ : (4*J)^200 ≤ (n b)^11) : 2*M b*R ≤ n b := by
  obtain ⟨_, _, _, hM, _, _, hn, _, _⟩ := sizes hb
  apply (Nat.pow_le_pow_iff_left (by decide : (200 : ℕ) ≠ 0)).mp
  calc
    _ = 2^200*((M b)^100)^2*(R^8)^25 := by
      rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul]
    _ ≤ 2^200*(2^100*b)^2*(J^8*b)^25 :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hM _)) (Nat.pow_le_pow_left hR _)
    _ = (4*J)^200*b^27 := by ring
    _ ≤ (n b)^11*((n b)^7)^27 := Nat.mul_le_mul hJ (Nat.pow_le_pow_left hn.le _)
    _ = _ := by rw [← pow_mul, ← pow_add]

theorem space {b d : ℕ} (hb : 2^14 ≤ b) (hd : 1 ≤ d)
    (hl : 131072*d ≤ (n b)^5) : 512*(n b)^2 ≤ b/d := by
  obtain ⟨_, _, _, _, _, _, _, hn, _⟩ := sizes hb
  apply (Nat.le_div_iff_mul_le (show 0 < d from hd)).2
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < (128 : ℕ))
  calc
    _ = (65536*d)*(n b)^2 := by ring
    _ ≤ (n b)^5*(n b)^2 :=
      Nat.mul_le_mul_right _ ((Nat.mul_le_mul_right d (by decide : 65536 ≤ 131072)).trans hl)
    _ = (n b)^7 := by rw [← pow_add]
    _ ≤ _ := hn

end BPSW.MinorPower

#check @BPSW.MinorPower.sizes
#check @BPSW.MinorPower.dominates
#check @BPSW.MinorPower.space
#print axioms BPSW.MinorPower.sizes
#print axioms BPSW.MinorPower.dominates
#print axioms BPSW.MinorPower.space
