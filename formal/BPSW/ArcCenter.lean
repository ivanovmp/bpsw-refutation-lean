import BPSW.ArcLift
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

set_option Elab.async false
set_option maxHeartbeats 650000

namespace BPSW.ArcCenter

theorem center {G q c : ℕ} [NeZero G] [NeZero q] (hqG : q ∣ G) (t : ℤ) :
    ZMod.stdAddChar ((↑(G/q*c:ℕ) : ZMod G) * (t : ZMod G)) =
      ZMod.stdAddChar ((c : ZMod q) * (t : ZMod q)) := by
  have hcastG : (↑(G/q*c:ℕ) : ZMod G) * (t : ZMod G) =
      (↑((↑(G/q*c:ℕ):ℤ) * t) : ZMod G) := by
    simp only [Int.cast_mul, Int.cast_natCast]
  have hcastq : (c : ZMod q) * (t : ZMod q) = (↑((c:ℤ)*t) : ZMod q) := by
    simp only [Int.cast_mul, Int.cast_natCast]
  rw [hcastG, hcastq, ZMod.stdAddChar_coe, ZMod.stdAddChar_coe]
  congr 1
  simp only [Int.cast_mul, Int.cast_natCast, Nat.cast_mul]
  have hq0 : (q:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne q
  have hG0 : (G:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne G
  have hEq : (↑(G/q:ℕ):ℂ)*(q:ℂ) = (G:ℂ) := by exact_mod_cast Nat.div_mul_cancel hqG
  have hdiv : (↑(G/q:ℕ):ℂ) ≠ 0 := by
    intro hz
    rw [hz, zero_mul] at hEq
    exact hG0 hEq.symm
  rw [← hEq]
  field_simp [hdiv, hq0]

theorem shift {G q c : ℕ} [NeZero G] [NeZero q] (hqG : q ∣ G) (r t : ℤ) :
    ZMod.stdAddChar (((↑(G/q*c:ℕ) : ZMod G) + (r : ZMod G)) * (t : ZMod G)) =
      ZMod.stdAddChar ((c : ZMod q) * (t : ZMod q)) *
        ZMod.stdAddChar ((r : ZMod G) * (t : ZMod G)) := by
  rw [add_mul, AddChar.map_add_eq_mul, center hqG t]

theorem address {G q c : ℕ} [NeZero G] [NeZero q] (hqG : q ∣ G) (r t : ℤ) :
    ZMod.stdAddChar ((ArcLift.addr G ((q,c),r)) * (t : ZMod G)) =
      ZMod.stdAddChar ((c : ZMod q) * (t : ZMod q)) *
        ZMod.stdAddChar ((r : ZMod G) * (t : ZMod G)) :=
  shift hqG r t

end BPSW.ArcCenter

#check @BPSW.ArcCenter.center
#check @BPSW.ArcCenter.shift
#check @BPSW.ArcCenter.address
#print axioms BPSW.ArcCenter.center
#print axioms BPSW.ArcCenter.shift
#print axioms BPSW.ArcCenter.address
