import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option Elab.async false
set_option maxHeartbeats 600000

namespace BPSW.SievePhi

noncomputable def phi (v : ℝ) := v * Real.exp (1-v)

theorem bound {v : ℝ} (hv : 0 ≤ v) : 0 ≤ phi v ∧ phi v ≤ 1 := by
  refine ⟨mul_nonneg hv (Real.exp_pos _).le, ?_⟩
  have he : v ≤ Real.exp (v-1) := by linarith [Real.add_one_le_exp (v-1)]
  calc
    phi v ≤ Real.exp (v-1) * Real.exp (1-v) := mul_le_mul_of_nonneg_right he (Real.exp_pos _).le
    _ = 1 := by rw [← Real.exp_add, show v-1+(1-v)=0 by ring, Real.exp_zero]

private theorem log_bound {v : ℝ} (hv : 0 < v) :
    Real.log v ≤ v-1-((v-1)/(v+1))^2 := by
  let a := (v+1)/2
  let z := 4*v/(v+1)^2
  have hDen : 0 < v+1 := by linarith
  have ha : 0 < a := div_pos hDen (by norm_num)
  have hz : 0 < z := div_pos (mul_pos (by norm_num) hv) (pow_pos hDen _)
  have hProd : a^2*z = v := by
    dsimp only [a,z]
    field_simp
    ring
  have hLog : Real.log v = 2 * Real.log a + Real.log z := by
    rw [← hProd, Real.log_mul (pow_ne_zero _ ha.ne') hz.ne', Real.log_pow]
    norm_num
  have hZ : z-1 = -((v-1)/(v+1))^2 := by
    dsimp only [z]
    field_simp
    ring
  have hA : 2*a = v+1 := by dsimp only [a]; ring
  linarith only [hLog, hZ, hA, Real.log_le_sub_one_of_pos ha, Real.log_le_sub_one_of_pos hz]

private theorem tail_ratio {u H x : ℝ} (hu : 0 < u) (hH : 0 < H) (hx : 0 ≤ x)
    (hout : x ≤ u-H ∨ u+H ≤ x) :
    (H/(2*u+H))^2 ≤ ((x/u-1)/(x/u+1))^2 := by
  have hDen : 0 < 2*u+H := by linarith
  have hxDen : 0 < x+u := by linarith
  have hFrac : (x/u-1)/(x/u+1) = (x-u)/(x+u) := by
    have hvDen : 0 < x/u+1 := by positivity
    field_simp
  rw [hFrac]
  have hNonneg := (div_pos hH hDen).le
  rcases hout with hl | hr
  · have hleft : H/(2*u+H) ≤ (u-x)/(x+u) := by
      calc
        _ ≤ H/(x+u) := div_le_div_of_nonneg_left hH.le hxDen (by linarith)
        _ ≤ _ := div_le_div_of_nonneg_right (by linarith) hxDen.le
    have hNeg : (u-x)/(x+u) = -((x-u)/(x+u)) := by
      rw [← neg_div]
      congr 1
      ring
    simpa only [hNeg, neg_sq] using pow_le_pow_left₀ hNonneg hleft 2
  · apply pow_le_pow_left₀ hNonneg
    apply (div_le_div_iff₀ hDen hxDen).2
    have hProd : 0 ≤ (2*u)*(x-(u+H)) :=
      mul_nonneg (by positivity) (sub_nonneg.mpr hr)
    nlinarith only [hProd]

theorem tail {u H x : ℝ} (hu : 0 < u) (hH : 0 < H) (hx : 0 ≤ x)
    (hout : x ≤ u-H ∨ u+H ≤ x) (m : ℕ) :
    phi (x/u) ^ (m+1) ≤ phi (x/u) * Real.exp (-(m:ℝ) * (H/(2*u+H))^2) := by
  rcases hx.eq_or_lt with rfl | hx'
  · simp [phi, pow_succ]
  let v := x/u
  let c := H/(2*u+H)
  have hv : 0 < v := div_pos hx' hu
  have hs : c^2 ≤ ((v-1)/(v+1))^2 := tail_ratio hu hH hx'.le hout
  have hphi : phi v ≤ Real.exp (-(c^2)) := by
    calc
      phi v = Real.exp (Real.log v + (1-v)) := by rw [phi, Real.exp_add, Real.exp_log hv]
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith only [log_bound hv, hs])
  have h0 := (bound hv.le).1
  change phi v ^ (m+1) ≤ phi v * Real.exp (-(m:ℝ) * c^2)
  calc
    _ = phi v * phi v ^ m := pow_succ' _ _
    _ ≤ phi v * (Real.exp (-(c^2)))^m := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 hphi _) h0
    _ = _ := by rw [← Real.exp_nat_mul, show (m:ℝ) * -(c^2) = -(m:ℝ) * c^2 by ring]

end BPSW.SievePhi

#check @BPSW.SievePhi.bound
#check @BPSW.SievePhi.tail
#print axioms BPSW.SievePhi.bound
#print axioms BPSW.SievePhi.tail
