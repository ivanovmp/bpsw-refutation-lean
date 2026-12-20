import BPSW.SieveShift
import BPSW.SieveLowCost

set_option Elab.async false
set_option maxHeartbeats 650000
open Filter BPSW.SieveDyadic BPSW.SieveLow BPSW.SieveShift

namespace BPSW.SieveLowPrice

variable {v : ℕ}

theorem numerator (hv : 1 ≤ v) :
    2*level v*((deg v+1+1:ℕ):ℝ)/(SieveLandau.scale (top v)/400) +
      4*Real.exp 1*axis v*(11/10) ≤ 1000000000000*(v:ℝ)^8 := by
  have hi : (1:ℝ) ≤ v := by exact_mod_cast hv
  have hp : (0:ℝ) < v := by linarith
  obtain ⟨hl,hu⟩ := axis_bounds hv
  have ha : 0 < axis v := (by positivity : 0 < (v:ℝ)^8/2).trans_le hl
  have h1 := mul_le_mul exp_bounds.2 hu ha.le (by norm_num)
  have h2 := mul_le_mul_of_nonneg_left log_bounds.2 (by positivity : 0 ≤ (v:ℝ)^5)
  have h3 := mul_le_mul_of_nonneg_left log_bounds.2 (by positivity : 0 ≤ (v:ℝ)^2)
  rw [scale_eq,div_div_eq_mul_div,div_div_eq_mul_div,div_one]
  unfold deg level
  push_cast
  linarith [pow_le_pow_right₀ hi (by decide : 2 ≤ 8),
    pow_le_pow_right₀ hi (by decide : 5 ≤ 8),pow_nonneg hp.le 8]

theorem bound : ∀ᶠ v : ℕ in atTop,
    cost (axis v) (width v) (level v) (deg v) (top v) ≤ 1/(2:ℝ)^(15*v) := by
  filter_upwards [eventually_ge_atTop 1000,input,dominates 1000000000000 8] with v hv h hh
  have hv' : 1 ≤ v := by omega
  have hp : (0:ℝ) < v := by exact_mod_cast hv'
  have ha : 0 < SieveLandau.scale (top v) := by
    have hl := Real.log_pos (by norm_num : (1:ℝ) < 2)
    rw [scale_eq]
    positivity
  have hm : 16*v ≤ deg v := by
    have h3 := Nat.pow_le_pow_right hv' (by decide : 1 ≤ 3)
    unfold deg
    rw [pow_one] at h3
    omega
  refine (SieveLowCost.bound h.pos h.width h.top ha (gap hv).2 hm (decay hv')).trans ?_
  refine (div_le_div_of_nonneg_right ((numerator hv').trans hh) (by positivity)).trans_eq ?_
  rw [show 16*v = v + 15*v by omega,pow_add,← div_div,div_self (by positivity)]

end BPSW.SieveLowPrice

#check @BPSW.SieveLowPrice.numerator
#check @BPSW.SieveLowPrice.bound
#print axioms BPSW.SieveLowPrice.numerator
#print axioms BPSW.SieveLowPrice.bound
