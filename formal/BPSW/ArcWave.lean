import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

set_option Elab.async false

namespace BPSW.ArcWave

theorem eq_exp {G : ℕ} [NeZero G] (r t : ℤ) :
    ZMod.stdAddChar ((r : ZMod G) * (t : ZMod G)) =
      Complex.exp (2*(Real.pi:ℂ)*Complex.I*(r:ℂ)*(t:ℂ)/(G:ℂ)) := by
  rw [← Int.cast_mul, ZMod.stdAddChar_coe, Int.cast_mul]
  congr 1
  ring

end BPSW.ArcWave

#check @BPSW.ArcWave.eq_exp
#print axioms BPSW.ArcWave.eq_exp
