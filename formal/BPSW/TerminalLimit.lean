import BPSW.TerminalClip

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical
open Filter BPSW.SlotRows BPSW.SlotReplace BPSW.MassConvolution

namespace BPSW.TerminalLimit


open BPSW.TerminalMean BPSW.TerminalClip

private theorem ratio (a c : ℝ) :
    Tendsto (fun N : ℕ => (a * Real.log (↑(2*N:ℕ):ℝ) + c)/Real.log N) atTop (nhds a) := by
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hh : Tendsto (fun N : ℕ => a + (a*Real.log 2+c)*(Real.log N)⁻¹) atTop (nhds a) := by
    simpa only [Pi.inv_apply,Function.comp_def,mul_zero,add_zero] using
      ((ht.inv_tendsto_atTop).const_mul (a*Real.log 2+c)).const_add a
  refine hh.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with N hn
  have hl := Real.log_pos (by exact_mod_cast (show 1 < N by omega) : (1:ℝ) < N)
  rw [Nat.cast_mul,Nat.cast_ofNat,Real.log_mul (by positivity) (by positivity)]
  field_simp
  ring

theorem uniform (j : ℕ) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ N : ℕ in atTop, ∀ w y : ℕ, 1 ≤ y → y ≤ 2*N →
      Real.log y ≤ a*Real.log (↑(2*N:ℕ):ℝ) →
      μ N w (j+1) (test y) ≤ 24*a^j := by
  have ht := ((ratio 1 0).const_mul 12).mul ((ratio a (6*j)).pow j)
  simp only [one_mul,add_zero,mul_one] at ht
  have hh : 12*a^j < 24*a^j := by linarith only [show 0 < a^j by positivity]
  filter_upwards [eventually_ge_atTop 2,ht.eventually (gt_mem_nhds hh)] with N hn he
  intro w y hy hx hl
  have hp := Real.log_pos (by exact_mod_cast (show 1 < N by omega) : (1:ℝ) < N)
  have hu := Real.log_nonneg (by exact_mod_cast (show 1 ≤ 2*N by omega) : 1 ≤ (↑(2*N:ℕ):ℝ))
  refine (upper w j hn hy hx).trans (le_trans ?_ (le_of_lt he))
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (div_nonneg
    (add_nonneg (Real.log_nonneg (by exact_mod_cast hy)) (by positivity)) hp.le)
    (div_le_div_of_nonneg_right (add_le_add hl le_rfl) hp.le) j) (by positivity)

end BPSW.TerminalLimit

#check @BPSW.TerminalLimit.uniform
#print axioms BPSW.TerminalLimit.uniform
