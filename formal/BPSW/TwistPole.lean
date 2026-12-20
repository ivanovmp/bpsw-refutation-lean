import BPSW.SievePole

set_option Elab.async false
set_option maxHeartbeats 850000

open scoped Topology
open Filter Metric DirichletCharacter

namespace BPSW.TwistPole

private noncomputable abbrev G := LFunctionTrivChar₁ 1

private theorem g_one : G 1 = 1 := by simp [G, LFunctionTrivChar₁]

private theorem pole {z : ℂ} (hz : z ≠ 1) : G z = (z-1)*riemannZeta z := by
  unfold G LFunctionTrivChar₁
  rw [Function.update_of_ne hz, LFunctionTrivChar, LFunction_modOne_eq]

theorem radius : ∃ ε : ℝ, 0 < ε ∧ ∀ z : ℂ, 0 < ‖z-1‖ → ‖z-1‖ < ε →
    riemannZeta z ≠ 0 ∧ ‖(z-1)*logDeriv riemannZeta z + 1‖ ≤ 1/100 := by
  have hd : Differentiable ℂ G := differentiable_LFunctionTrivChar₁ 1
  have hc : ContinuousAt (logDeriv G) 1 :=
    (hd.contDiff.continuous_deriv le_rfl).continuousAt.div hd.continuous.continuousAt
      (by rw [g_one]; exact one_ne_zero)
  have hnz : ∀ᶠ z : ℂ in nhds 1, 0 < ‖G z‖ :=
    hd.continuous.continuousAt.norm.eventually (lt_mem_nhds (by
      change 0 < ‖G (1:ℂ)‖
      rw [g_one, norm_one]
      norm_num))
  have hs : ContinuousAt (fun z : ℂ => ‖(z-1)*logDeriv G z‖) 1 :=
    ((continuousAt_id.sub continuousAt_const).mul hc).norm
  have hs' : ∀ᶠ z : ℂ in nhds 1, ‖(z-1)*logDeriv G z‖ < 1/100 :=
    hs.eventually (gt_mem_nhds (by norm_num))
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff_ball.mp (hnz.and hs')
  refine ⟨ε, hε, ?_⟩
  intro z hz hdist
  obtain ⟨hpos, hsmall⟩ := hb z (by simpa only [mem_ball, dist_eq_norm] using hdist)
  have hzne : z ≠ 1 := sub_ne_zero.mp (norm_pos_iff.mp hz)
  have hn : riemannZeta z ≠ 0 := by
    intro h0
    exact (norm_pos_iff.mp hpos) (by rw [pole hzne, h0, mul_zero])
  have he : logDeriv G z = logDeriv riemannZeta z + (z-1)⁻¹ := by
    rw [logDeriv_apply, logDeriv_apply, pole hzne,
      deriv_LFunctionTrivChar₁_apply_of_ne_one 1 hzne, LFunctionTrivChar, LFunction_modOne_eq]
    field_simp [sub_ne_zero.mpr hzne, hn]
  have hid : (z-1)*logDeriv G z = (z-1)*logDeriv riemannZeta z + 1 := by
    rw [he, mul_add, mul_inv_cancel₀ (sub_ne_zero.mpr hzne)]
  exact ⟨hn, hid ▸ hsmall.le⟩

end BPSW.TwistPole

#check @BPSW.TwistPole.radius
#print axioms BPSW.TwistPole.radius