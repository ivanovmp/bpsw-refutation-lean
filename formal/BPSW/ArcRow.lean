import BPSW.ArcSmooth
import Mathlib.Data.Int.Interval

set_option Elab.async false
set_option maxHeartbeats 650000

open scoped Classical

namespace BPSW.ArcRow

theorem bound {M : ℕ} [NeZero M] (j : ZMod M) {P X : ℝ}
    (hP : 0 < P) (hX : 0 < X) (hPM : P*X ≤ (M:ℝ)) :
    ((Finset.univ.filter (fun i : ZMod M => |ArcSmooth.pt P j - ArcSmooth.pt P i| ≤ 3/X)).card : ℝ)
      ≤ 7*(M:ℝ)/(P*X) := by
  let S := Finset.univ.filter (fun i : ZMod M => |ArcSmooth.pt P j - ArcSmooth.pt P i| ≤ 3/X)
  let R : ℝ := 3*(M:ℝ)/(P*X)
  let r := ⌊R⌋₊
  let d (i : ZMod M) : ℤ := (j.val:ℤ)-(i.val:ℤ)
  have hPX : 0 < P*X := mul_pos hP hX
  have hM : 0 < (M:ℝ) := hPX.trans_le hPM
  have hR : 0 ≤ R := by dsimp only [R]; positivity
  have he (i : ZMod M) : ArcSmooth.pt P j - ArcSmooth.pt P i = P*(d i:ℝ)/(M:ℝ) := by
    simp only [ArcSmooth.pt, d, Int.cast_sub, Int.cast_natCast]
    ring
  have hmap (i : ZMod M) (hi : i ∈ S) : d i ∈ Finset.Icc (-(r:ℤ)) (r:ℤ) := by
    have hg := (Finset.mem_filter.mp hi).2
    rw [he, abs_div, abs_mul, abs_of_pos hP, abs_of_pos hM] at hg
    have hwide : |(d i:ℝ)| ≤ R := by
      apply (le_div_iff₀ hPX).mpr
      have hh := (div_le_div_iff₀ hM hX).mp hg
      simpa only [mul_assoc, mul_left_comm, mul_comm] using hh
    have hnat : (d i).natAbs ≤ r := (Nat.le_floor_iff hR).mpr (by
      rw [← Int.cast_natCast (d i).natAbs, Int.natCast_natAbs, Int.cast_abs]
      exact hwide)
    apply Finset.mem_Icc.mpr
    apply abs_le.mp
    simpa only [Int.natCast_natAbs] using Int.ofNat_le.mpr hnat
  have hinj : Set.InjOn d (S : Set (ZMod M)) := by
    intro i _ i' _ hh
    apply ZMod.val_injective M
    unfold d at hh
    omega
  have hcard : S.card ≤ 2*r+1 := calc
    _ ≤ (Finset.Icc (-(r:ℤ)) (r:ℤ)).card := Finset.card_le_card_of_injOn d hmap hinj
    _ = _ := by rw [Int.card_Icc]; omega
  have hOne : 1 ≤ (M:ℝ)/(P*X) := (le_div_iff₀ hPX).mpr (by simpa only [one_mul] using hPM)
  have hr : (r:ℝ) ≤ R := Nat.floor_le hR
  change (S.card:ℝ) ≤ _
  calc
    _ ≤ 2*(r:ℝ)+1 := by
      simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using
        (Nat.cast_le (α := ℝ)).mpr hcard
    _ ≤ 2*R+(M:ℝ)/(P*X) := by linarith only [hr, hOne]
    _ = _ := by unfold R; ring

end BPSW.ArcRow

#check @BPSW.ArcRow.bound
#print axioms BPSW.ArcRow.bound
