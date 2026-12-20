import Mathlib.Data.Nat.Basic
import Mathlib.Tactic.Ring

set_option Elab.async false

namespace BPSW.PairShort

private theorem axis_mul {H V N k Y : ℕ} (hY : Y ≤ 2^k) (hk : 2 ≤ k)
    (hN : H*V ≤ N) (hs : 2^(2*k)*H ≤ V) :
    (2*H)^2 * Y ≤ 2*N := by
  have hp : 2*Y ≤ (2:ℕ)^(2*k) := calc
    _ ≤ 2*2^k := Nat.mul_le_mul_left 2 hY
    _ = (2:ℕ)^(k+1) := (pow_succ' _ _).symm
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  calc
    _ = 2 * ((2*Y)*(H*H)) := by ring
    _ ≤ 2 * (2^(2*k)*(H*H)) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ hp)
    _ = 2 * (H*(2^(2*k)*H)) := by ring
    _ ≤ 2 * (H*V) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left H hs)
    _ ≤ _ := Nat.mul_le_mul_left 2 hN

theorem min_mul {H V N k Y : ℕ} (hY : Y ≤ 2^k) (hk : 2 ≤ k)
    (hN : H*V ≤ N) (hs : 2^(2*k)*H ≤ V ∨ 2^(2*k)*V ≤ H) :
    (2*min H V)^2 * Y ≤ 2*N := by
  rcases hs with hs | hs
  · exact (Nat.mul_le_mul_right Y (Nat.pow_le_pow_left
      (Nat.mul_le_mul_left 2 (min_le_left H V)) 2)).trans (axis_mul hY hk hN hs)
  · have hN' : V*H ≤ N := by simpa only [mul_comm V H] using hN
    exact (Nat.mul_le_mul_right Y (Nat.pow_le_pow_left
      (Nat.mul_le_mul_left 2 (min_le_right H V)) 2)).trans (axis_mul hY hk hN' hs)

theorem bound {H V N k Y : ℕ} (hY0 : 0 < Y) (hY : Y ≤ 2^k) (hk : 2 ≤ k)
    (hN : H*V ≤ N) (hs : 2^(2*k)*H ≤ V ∨ 2^(2*k)*V ≤ H) :
    (2*H)^2 ≤ 2*N/Y ∨ (2*V)^2 ≤ 2*N/Y := by
  have hh := (Nat.le_div_iff_mul_le hY0).mpr (min_mul hY hk hN hs)
  rcases le_total H V with h | h
  · exact Or.inl (by simpa only [min_eq_left h] using hh)
  · exact Or.inr (by simpa only [min_eq_right h] using hh)

end BPSW.PairShort

#check @BPSW.PairShort.bound
#check @BPSW.PairShort.min_mul
#print axioms BPSW.PairShort.bound
#print axioms BPSW.PairShort.min_mul
