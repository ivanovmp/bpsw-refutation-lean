import Mathlib.Data.Int.CardIntervalMod
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option Elab.async false
open scoped Classical

namespace BPSW.PrimeInterval

/-- The count of any residue class in a half-open interval differs
from its length divided by the modulus by at most one. -/
theorem count {A B m : ℕ} (a : ℕ) (hab : A ≤ B) (hm : 0 < m) :
    |(((Finset.Ioc A B).filter (fun n => Nat.ModEq m n a)).card : ℝ) -
        ((B : ℝ)-A)/m| ≤ 1 := by
  let x : ℚ := ((A : ℚ)-a)/m
  let y : ℚ := ((B : ℚ)-a)/m
  let N := ((Finset.Ioc A B).filter (fun n => Nat.ModEq m n a)).card
  have hm' : (0 : ℚ) < m := Nat.cast_pos.mpr hm
  have hxy : x ≤ y := div_le_div_of_nonneg_right (sub_le_sub_right (Nat.cast_le.mpr hab) _) hm'.le
  have hFloor : 0 ≤ ⌊y⌋ - ⌊x⌋ := sub_nonneg.mpr (Int.floor_mono hxy)
  have hCount : (N : ℤ) = ⌊y⌋ - ⌊x⌋ := by
    have he := Nat.Ioc_filter_modEq_card A B hm a
    change (N : ℤ) = max (⌊y⌋ - ⌊x⌋) 0 at he
    rwa [max_eq_left hFloor] at he
  have hReal : (N : ℝ) = (⌊y⌋ : ℝ) - (⌊x⌋ : ℝ) := by exact_mod_cast hCount
  have hxLower : (⌊x⌋ : ℝ) ≤ (x : ℝ) := by exact_mod_cast Int.floor_le x
  have hxUpper : (x : ℝ) < (⌊x⌋ : ℝ) + 1 := by exact_mod_cast Int.lt_floor_add_one x
  have hyLower : (⌊y⌋ : ℝ) ≤ (y : ℝ) := by exact_mod_cast Int.floor_le y
  have hyUpper : (y : ℝ) < (⌊y⌋ : ℝ) + 1 := by exact_mod_cast Int.lt_floor_add_one y
  have hDifference : (y : ℝ) - (x : ℝ) = ((B : ℝ)-A)/m := by
    dsimp only [x,y]
    push_cast
    ring
  change |(N : ℝ) - ((B : ℝ)-A)/m| ≤ 1
  rw [hReal, ← hDifference, abs_le]
  constructor <;> linarith only [hxLower,hxUpper,hyLower,hyUpper]

end BPSW.PrimeInterval

#check @BPSW.PrimeInterval.count
#print axioms BPSW.PrimeInterval.count
