import BPSW.SievePole

set_option Elab.async false
set_option maxHeartbeats 850000

open scoped Topology
open Filter Metric DirichletCharacter

namespace BPSW.TwistRegular

noncomputable abbrev G : ℂ → ℂ := DirichletCharacter.LFunctionTrivChar₁ 1
noncomputable def Z : ℂ → ℂ := dslope G 1

theorem G_one : G 1 = 1 := by simp [G, LFunctionTrivChar₁]

theorem G_apply {z : ℂ} (hz : z ≠ 1) : G z = (z-1)*riemannZeta z := by
  unfold G LFunctionTrivChar₁
  rw [Function.update_of_ne hz, LFunctionTrivChar, LFunction_modOne_eq]

theorem logDeriv_G {z : ℂ} (hz : z ≠ 1) (hne : riemannZeta z ≠ 0) :
    logDeriv G z = (z-1)⁻¹ + logDeriv riemannZeta z := by
  rw [add_comm ((z-1)⁻¹), logDeriv_apply, logDeriv_apply, G_apply hz,
    deriv_LFunctionTrivChar₁_apply_of_ne_one 1 hz, LFunctionTrivChar, LFunction_modOne_eq]
  field_simp [sub_ne_zero.mpr hz, hne]

theorem differentiable_Z : Differentiable ℂ Z := by
  exact differentiableOn_univ.mp
    ((Complex.differentiableOn_dslope (Filter.univ_mem : (Set.univ : Set ℂ) ∈ nhds (1:ℂ))).mpr
      (differentiable_LFunctionTrivChar₁ 1).differentiableOn)

theorem Z_apply {z : ℂ} (hz : z ≠ 1) : Z z = riemannZeta z - (z-1)⁻¹ := by
  rw [Z, dslope_of_ne _ hz, slope_def_field, G_apply hz, G_one, sub_div,
    mul_div_cancel_left₀ _ (sub_ne_zero.mpr hz), one_div]

theorem radius : ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ z : ℂ, ‖z-1‖ < ε →
    G z ≠ 0 ∧ ‖logDeriv G z‖ ≤ C ∧ ‖Z z‖ ≤ C := by
  have hd : Differentiable ℂ G := differentiable_LFunctionTrivChar₁ 1
  have hc : ContinuousAt (logDeriv G) 1 :=
    (hd.contDiff.continuous_deriv le_rfl).continuousAt.div hd.continuous.continuousAt
      (by rw [G_one]; exact one_ne_zero)
  let C := max ‖logDeriv G (1:ℂ)‖ ‖Z (1:ℂ)‖ + 1
  have hC₁ : ‖logDeriv G (1:ℂ)‖ < C :=
    (le_max_left ‖logDeriv G (1:ℂ)‖ ‖Z (1:ℂ)‖).trans_lt (by dsimp [C]; linarith)
  have hC₂ : ‖Z (1:ℂ)‖ < C :=
    (le_max_right ‖logDeriv G (1:ℂ)‖ ‖Z (1:ℂ)‖).trans_lt (by dsimp [C]; linarith)
  have hC : 0 < C := (norm_nonneg _).trans_lt hC₁
  have hnz : ∀ᶠ z : ℂ in nhds 1, 0 < ‖G z‖ :=
    hd.continuous.continuousAt.norm.eventually (lt_mem_nhds (by
      change 0 < ‖G (1:ℂ)‖
      rw [G_one, norm_one]
      norm_num))
  have hLog : ∀ᶠ z : ℂ in nhds 1, ‖logDeriv G z‖ < C := hc.norm.eventually (gt_mem_nhds hC₁)
  have hZ : ∀ᶠ z : ℂ in nhds 1, ‖Z z‖ < C :=
    differentiable_Z.continuous.continuousAt.norm.eventually (gt_mem_nhds hC₂)
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff_ball.mp (hnz.and (hLog.and hZ))
  refine ⟨ε, C, hε, hC, ?_⟩
  intro z hz
  obtain ⟨hn, hl, hZ'⟩ := hb z (by simpa only [mem_ball, dist_eq_norm] using hz)
  exact ⟨norm_pos_iff.mp hn, hl.le, hZ'.le⟩

end BPSW.TwistRegular

#check @BPSW.TwistRegular.G_one
#check @BPSW.TwistRegular.G_apply
#check @BPSW.TwistRegular.logDeriv_G
#check @BPSW.TwistRegular.differentiable_Z
#check @BPSW.TwistRegular.Z_apply
#check @BPSW.TwistRegular.radius
#print axioms BPSW.TwistRegular.G_one
#print axioms BPSW.TwistRegular.G_apply
#print axioms BPSW.TwistRegular.logDeriv_G
#print axioms BPSW.TwistRegular.differentiable_Z
#print axioms BPSW.TwistRegular.Z_apply
#print axioms BPSW.TwistRegular.radius