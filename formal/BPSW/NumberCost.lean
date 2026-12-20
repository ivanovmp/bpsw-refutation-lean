import BPSW.NumberMix

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical
open BPSW.HitTorsion

namespace BPSW.NumberCost

variable {d V K l h p g B u τ t b j : ℕ}

def control (V b g τ : ℕ) (hb : 0 < b) (hv : V ≤ 2^(g*(2*b)))
    (ht : b+1 ≤ τ*2) : Control V where
  b := b
  pos := hb
  cap j := 2^g*j^τ
  h j hj := by
    rw [mul_pow,← pow_mul,← pow_mul]
    exact Nat.mul_le_mul hv (Nat.pow_le_pow_right hj (by
      linarith only [Nat.mul_le_mul_left b ht]))

theorem high (C : Control V) (hd : d ≤ 2^B) (j : ℕ) :
    (amount C d K (2^l) (2^h) (2^p) j:ℝ) ≤ (2:ℝ)^(B+3*h+K) := by
  have he : amount C d K (2^l) (2^h) (2^p) j ≤ 2^B*((2^h)^3*2^K) := by
    unfold amount
    apply Nat.mul_le_mul hd
    split
    · exact min_le_left _ _
    · exact le_rfl
  rw [← pow_mul,← pow_add,← pow_add,← add_assoc,mul_comm h] at he
  exact_mod_cast he

theorem low (C : Control V) (hd : d ≤ 2^B)
    (hc : ∀ j, C.cap j ≤ 2^g*j^τ) (hj : j < 2^p) :
    (amount C d K (2^l) (2^h) (2^p) j:ℝ) ≤ (2:ℝ)^(B+3*l+K+g)*(j:ℝ)^τ := by
  have he : amount C d K (2^l) (2^h) (2^p) j ≤
      2^B*((2^l)^3*2^K*(2^g*j^τ)) := by
    rw [amount,if_pos hj]
    exact Nat.mul_le_mul hd ((min_le_right _ _).trans (Nat.mul_le_mul_left _ (hc j)))
  rw [← pow_mul,mul_comm l] at he
  simp only [← mul_assoc,← pow_add,← add_assoc] at he
  exact_mod_cast he

theorem top {y s : ℕ} (ht : 10+p+6*y+5*s ≤ p*s) :
    800*2^p*(2^y)^6*32^s ≤ (2^p)^s := by
  refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (by decide : 800 ≤ 2^10)))).trans ?_
  rw [show (32:ℕ) = 2^5 by decide,← pow_mul,← pow_mul,← pow_mul,
    ← pow_add,← pow_add,← pow_add,mul_comm y]
  exact Nat.pow_le_pow_right (by decide) ht

end BPSW.NumberCost

#check @BPSW.NumberCost.control
#check @BPSW.NumberCost.high
#check @BPSW.NumberCost.low
#check @BPSW.NumberCost.top
#print axioms BPSW.NumberCost.control
#print axioms BPSW.NumberCost.high
#print axioms BPSW.NumberCost.low
#print axioms BPSW.NumberCost.top
