import BPSW.SlotAverage

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical
open Filter BPSW.MassBox BPSW.MassRough BPSW.MassData BPSW.MassClass BPSW.SlotPrice BPSW.SlotSum

namespace BPSW.SlotApprox


variable {a b d δ e s t u x c y : ℝ}

theorem enclose (hx : 0 ≤ x) (hd : 0 < δ) (hu : δ ≤ 1/8) (he : e ≤ δ)
    (hl : (1-e)*x-d ≤ s) (hh : s ≤ x/(1-e)+d)
    (hc : d ≤ δ*x) (ha : s ≤ a) (hb : a ≤ (1+δ)*s) :
    (1-2*δ)*x ≤ a ∧ a ≤ (1+5*δ)*x := by
  have ht : x/(1-e) ≤ (1+2*δ)*x := by
    rw [div_le_iff₀ (by linarith)]
    have h : 1 ≤ (1+2*δ)*(1-e) := by
      nlinarith only [mul_nonneg hd.le (sub_nonneg.mpr hu),
        mul_le_mul_of_nonneg_left he (show 0 ≤ 1+2*δ by positivity)]
    linarith only [mul_le_mul_of_nonneg_right h hx]
  have hw : s ≤ (1+3*δ)*x := by linarith only [hh,ht,hc]
  constructor
  · linarith only [hl,hc,ha,mul_le_mul_of_nonneg_right he hx]
  · have h : (1+δ)*(1+3*δ) ≤ 1+5*δ := by nlinarith
    linarith only [hb,mul_le_mul_of_nonneg_left hw (show 0 ≤ 1+δ by positivity),
      mul_le_mul_of_nonneg_right h hx]

theorem difference (hx : 0 < x) (hc : 0 ≤ c)
    (ha : (1-2*δ)*(x*c) ≤ a ∧ a ≤ (1+5*δ)*(x*c))
    (hb : (1-2*δ)*x ≤ b ∧ b ≤ (1+5*δ)*x) :
    |(a - c*b)/x| ≤ 7*δ*c := by
  rw [abs_div,abs_of_pos hx,div_le_iff₀ hx,abs_le]
  constructor <;> linarith only [ha.1,ha.2,mul_le_mul_of_nonneg_left hb.1 hc,
    mul_le_mul_of_nonneg_left hb.2 hc]

end BPSW.SlotApprox

#check @BPSW.SlotApprox.enclose
#check @BPSW.SlotApprox.difference
#print axioms BPSW.SlotApprox.enclose
#print axioms BPSW.SlotApprox.difference
