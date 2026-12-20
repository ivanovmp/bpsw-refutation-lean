import BPSW.SieveDyadic
import Mathlib.Tactic.Ring

set_option Elab.async false
set_option maxHeartbeats 600000
open BPSW.SieveDyadic

namespace BPSW.SieveRadix

def radix (v : ℕ) := 2^(v^8/10000)

theorem shape {v : ℕ} (hv : 20000 ≤ v) :
    top v ≤ radix v ∧ (radix v)^10000 ≤ lo v ∧ hi v ≤ radix v * lo v ∧
      hi v ≤ (radix v)^40000 ∧ lo v ≤ mid v ∧ 8*mid v ≤ hi v := by
  let q := v^8 / 10000
  have h2v : 2*v ≤ v^7 := by
    calc
      _ ≤ v*v := Nat.mul_le_mul_right v (by omega)
      _ = v^2 := (pow_two v).symm
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by decide)
  have hBit : 2*v^7 ≤ q := by
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 10000)).mpr
    calc
      2*v^7*10000 = v^7*20000 := by ring
      _ ≤ v^7*v := Nat.mul_le_mul_left _ hv
      _ = v^8 := (pow_succ v 7).symm
  have hFloor : q*10000 ≤ v^8 := Nat.div_mul_le_self _ _
  have hRemainder := Nat.mod_add_div (v^8) 10000
  change v^8%10000 + 10000*q = v^8 at hRemainder
  have hMod := Nat.mod_lt (v^8) (by decide : 0 < 10000)
  have hHi : v^8 + 2*v^7 ≤ q*40000 := by omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [top, cut, radix, ← pow_mul]
    exact Nat.pow_le_pow_right (by decide : 1 ≤ 2) (show v*4 ≤ q by omega)
  · rw [radix, lo, ← pow_mul]
    exact Nat.pow_le_pow_right (by decide : 1 ≤ 2) hFloor
  · rw [hi, bits, radix, lo, ← pow_add]
    exact Nat.pow_le_pow_right (by decide : 1 ≤ 2) (show v^8+2*v^7 ≤ q+v^8 by omega)
  · rw [hi, bits, radix, ← pow_mul]
    exact Nat.pow_le_pow_right (by decide : 1 ≤ 2) hHi
  · rw [lo, mid]
    exact Nat.pow_le_pow_right (by decide : 1 ≤ 2) (Nat.le_add_right _ _)
  · rw [hi, bits, mid, show (8 : ℕ) = 2^3 by decide, ← pow_add]
    exact Nat.pow_le_pow_right (by decide : 1 ≤ 2) (show 3+(v^8+v^7) ≤ v^8+2*v^7 by omega)

theorem width {v g : ℕ} (hg : 4410000 ≤ g) :
    (2^(v^8/g))^441 ≤ radix v := by
  rw [radix, ← pow_mul]
  apply Nat.pow_le_pow_right (by decide : 1 ≤ 2)
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 10000)).mpr
  calc
    (v^8/g)*441*10000 = (v^8/g)*4410000 := by ring
    _ ≤ (v^8/g)*g := Nat.mul_le_mul_left _ hg
    _ ≤ _ := Nat.div_mul_le_self _ _

end BPSW.SieveRadix

#check @BPSW.SieveRadix.shape
#check @BPSW.SieveRadix.width
#print axioms BPSW.SieveRadix.shape
#print axioms BPSW.SieveRadix.width
