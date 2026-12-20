import BPSW.SievePage

set_option Elab.async false
set_option maxHeartbeats 600000
open BPSW.SievePage

namespace BPSW.SieveLandau

noncomputable def scale (R : ℕ) := 1 / (20000 * Real.log R)

theorem shrink (ε : ℝ) (hε : 0 < ε) :
    ∃ B : ℕ, ∀ R : ℕ, B ≤ R → 0 < scale R ∧ scale R < ε := by
  obtain ⟨B,hB⟩ := exists_nat_gt (Real.exp (1/ε))
  refine ⟨B,fun R hR => ?_⟩
  have he := hB.trans_le (Nat.cast_le.mpr hR)
  have hy : 0 < (R:ℝ) := (Real.exp_pos _).trans he
  have hl := (Real.lt_log_iff_exp_lt hy).mpr he
  have hlog : 0 < Real.log R := (by positivity : 0 < 1/ε).trans hl
  unfold scale
  refine ⟨by positivity,?_⟩
  rw [div_lt_iff₀ (by positivity)]
  have hh := (div_lt_iff₀ hε).mp hl
  linarith

private theorem numeric {R : ℕ} (hR : 1000 ≤ R) :
    16*(R:ℝ)^2 ≤ scale R * Real.exp (5 * Real.log R) := by
  have h : (1000:ℝ) ≤ R := by exact_mod_cast hR
  have hp : 0 < (R:ℝ) := by linarith
  have hl := Real.log_pos (show (1:ℝ) < R by linarith)
  have he : Real.exp (5 * Real.log R) = (R:ℝ)^5 := by
    rw [show (5:ℝ) = ↑(5:ℕ) by norm_num,Real.exp_nat_mul,Real.exp_log hp]
  rw [he,scale,one_div,inv_mul_eq_div,le_div_iff₀ (by positivity)]
  calc
    _ ≤ 16*(R:ℝ)^2 * (20000*R) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (Real.log_le_self hp.le) (by norm_num)) (by positivity)
    _ = 320000*(R:ℝ)^3 := by ring
    _ ≤ (R:ℝ)^2 * (R:ℝ)^3 := by
      exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
    _ = _ := by ring

/-- For all sufficiently large conductor bounds there is at most one
primitive nonprincipal character with a zero in the closed disk about
one of radius 1/(2000000 log R), and any such character is quadratic. -/
theorem page : ∃ B : ℕ, ∀ R : ℕ, B ≤ R → Small (scale R) ∧ Single R (scale R) := by
  obtain ⟨ε,hε,hs⟩ := small
  obtain ⟨B,hB⟩ := shrink ε hε
  refine ⟨max B 1000,fun R hR => ?_⟩
  obtain ⟨hb,hr⟩ := max_le_iff.mp hR
  obtain ⟨h0,h1⟩ := hB R hb
  have ha := hs (scale R) h0 h1
  have hl := Real.log_pos (show (1:ℝ) < R by exact_mod_cast (show 1 < R by omega))
  refine ⟨ha,single ha (by positivity) ?_ (numeric hr)⟩
  unfold scale
  field_simp
  norm_num

end BPSW.SieveLandau

#check @BPSW.SieveLandau.shrink
#check @BPSW.SieveLandau.page
#print axioms BPSW.SieveLandau.shrink
#print axioms BPSW.SieveLandau.page
