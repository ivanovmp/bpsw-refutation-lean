import BPSW.SieveDyadic

set_option Elab.async false
set_option maxHeartbeats 650000
open Filter BPSW.SieveDyadic BPSW.SieveLow

namespace BPSW.SieveShift

variable {v : ℕ}

theorem shifts (hv : 1000 ≤ v) :
    0 < shift (axis v) (deg v) ∧ shift (axis v) (deg v) ≤ 1/(v:ℝ)^4 ∧
    0 < 1/(2*axis v) ∧ 1/(2*axis v) ≤ 1/(v:ℝ)^4 ∧
    ((deg v+1:ℕ):ℝ) * Real.log 8 ≤ axis v/2 := by
  have hx : (1000:ℝ) ≤ v := by exact_mod_cast hv
  have hi : (1:ℝ) ≤ v := by linarith
  have hp : (0:ℝ) < v := by linarith
  have h8 := (axis_bounds (v := v) (by omega)).1
  have ha : 0 < axis v := (by positivity : 0 < (v:ℝ)^8/2).trans_le h8
  have h4 : 2*((deg v+1:ℕ):ℝ) ≤ (v:ℝ)^4 := by
    unfold deg
    push_cast
    nlinarith [one_le_pow₀ hi (n := 3),mul_le_mul_of_nonneg_right hx (by positivity : 0 ≤ (v:ℝ)^3)]
  have hs : ((deg v+1:ℕ):ℝ) * (v:ℝ)^4 ≤ axis v := by
    nlinarith [mul_le_mul_of_nonneg_right h4 (by positivity : 0 ≤ (v:ℝ)^4)]
  unfold shift
  refine ⟨by positivity,(div_le_div_iff₀ ha (by positivity)).mpr (by linarith),
    by positivity,one_div_le_one_div_of_le (by positivity) ?_,?_⟩
  · linarith [pow_le_pow_right₀ hi (by decide : 4 ≤ 8)]
  · have hl : 2*Real.log 8 ≤ (v:ℝ)^4 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 8),
        pow_le_pow_right₀ hi (by decide : 1 ≤ 4)]
    nlinarith [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (deg v+1))]

theorem gap (hv : 1000 ≤ v) :
    shift (axis v) (deg v) ≤ SieveLandau.scale (top v) / 200 ∧
    Real.exp 1 * shift (axis v) (deg v) ≤ (SieveLandau.scale (top v) / 400) / 2 := by
  have hx : (1000:ℝ) ≤ v := by exact_mod_cast hv
  have hp : (0:ℝ) < v := by linarith
  have hl := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have he : 4 * (1/(v:ℝ)^4) ≤ (SieveLandau.scale (top v) / 400) / 2 := by
    rw [scale_eq]
    field_simp
    linarith [log_bounds.2,pow_le_pow_left₀ (by norm_num) hx 3]
  have hs := (shifts hv).2.1
  exact ⟨by linarith [(shifts hv).1],(mul_le_mul exp_bounds.2 hs
    (shifts hv).1.le (by norm_num)).trans he⟩

theorem growth : ∀ᶠ v : ℕ in atTop,
    16*(top v:ℝ) ≤ shift (axis v) (deg v) * Real.exp (level v) := by
  filter_upwards [eventually_ge_atTop 1,dominates 32 8] with v hv h
  have hp : (0:ℝ) < v := by exact_mod_cast hv
  obtain ⟨hl,hu⟩ := axis_bounds hv
  have ha : 0 < axis v := (by positivity : 0 < (v:ℝ)^8/2).trans_le hl
  have hh : 16*axis v ≤ (2:ℝ)^v := by linarith
  have ht : (top v:ℝ) = 2^(4*v) := by unfold top cut; push_cast; rw [mul_comm,pow_mul]
  have he : (2:ℝ)^(16*v) ≤ Real.exp (level v) := by
    refine (pow_le_pow_left₀ (by norm_num) exp_bounds.1 (16*v)).trans_eq ?_
    rw [← Real.exp_nat_mul,level]
    push_cast
    ring_nf
  rw [ht,shift,div_mul_eq_mul_div,le_div_iff₀ ha]
  calc
    _ = (16*axis v) * 2^(4*v) := by ring
    _ ≤ (2:ℝ)^v * 2^(4*v) := mul_le_mul_of_nonneg_right hh (by positivity)
    _ ≤ (2:ℝ)^(16*v) := by rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by omega)
    _ ≤ _ := he.trans (le_mul_of_one_le_left (Real.exp_pos _).le
      (by exact_mod_cast Nat.succ_pos (deg v)))

theorem input : ∀ᶠ v : ℕ in atTop,
    Input (axis v) (width v) (level v) (deg v) (top v) (lo v) (hi v) := by
  obtain ⟨ε,hε,hs⟩ := SievePage.small
  obtain ⟨n,hn⟩ := exists_nat_gt (1/ε)
  filter_upwards [eventually_ge_atTop 1000,eventually_ge_atTop n,growth] with v hv hv' hg
  have hp : (0:ℝ) < v := by exact_mod_cast (show 0 < v by omega)
  have hl := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hh : 1/(v:ℝ)^4 < ε := by
    rw [div_lt_iff₀ (by positivity),mul_comm]
    apply (div_lt_iff₀ hε).mp
    exact (hn.trans_le (Nat.cast_le.mpr hv')).trans_le (by
      simpa using pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ v by omega) : (1:ℝ) ≤ v)
        (by decide : 1 ≤ 4))
  obtain ⟨h0,h1,h2,h3,_⟩ := shifts hv
  exact ⟨by unfold axis; positivity,by unfold width; positivity,by unfold level; positivity,
    hs _ h0 (h1.trans_lt hh),hs _ h2 (h3.trans_lt hh),(gap hv).1,hg,outer v⟩

end BPSW.SieveShift

#check @BPSW.SieveShift.shifts
#check @BPSW.SieveShift.gap
#check @BPSW.SieveShift.growth
#check @BPSW.SieveShift.input
#print axioms BPSW.SieveShift.shifts
#print axioms BPSW.SieveShift.gap
#print axioms BPSW.SieveShift.growth
#print axioms BPSW.SieveShift.input
