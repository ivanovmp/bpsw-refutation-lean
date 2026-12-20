import BPSW.SieveTwist

set_option Elab.async false
set_option maxHeartbeats 600000
open scoped Topology
open Metric DirichletCharacter BPSW.SieveZero

namespace BPSW.SievePole

private noncomputable abbrev G := LFunctionTrivChar₁ 1

private theorem g_one : G 1 = 1 := by simp [G,LFunctionTrivChar₁]

private theorem pole {a : ℝ} (ha : 0 < a) :
    G (center a) = ↑a * riemannZeta (center a) ∧
    logDeriv G (center a) = logDeriv riemannZeta (center a) + (a:ℂ)⁻¹ := by
  have hn : center a ≠ 1 := by
    intro he
    have := dist_one ha
    rw [he,dist_self] at this
    exact ha.ne this
  have hz : riemannZeta (center a) ≠ 0 :=
    riemannZeta_ne_zero_of_one_lt_re (by simp [center,ha])
  have he : G (center a) = ↑a * riemannZeta (center a) := by
    unfold G LFunctionTrivChar₁
    rw [Function.update_of_ne hn,LFunctionTrivChar,LFunction_modOne_eq]
    simp [center]
  refine ⟨he,?_⟩
  rw [logDeriv_apply, logDeriv_apply, he, deriv_LFunctionTrivChar₁_apply_of_ne_one 1 hn,
    LFunctionTrivChar,LFunction_modOne_eq,show center a - 1 = (a:ℂ) by simp [center]]
  have ha0 : (a:ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  field_simp


/-- Uniform in every conductor. Only the single zeta function is used here. -/
theorem radius : ∃ ε : ℝ, 0 < ε ∧ ∀ a : ℝ, 0 < a → a < ε →
    a * ‖riemannZeta (center a)‖ ≤ 2 ∧ -(11/10) ≤ score riemannZeta a := by
  have hd : Differentiable ℂ G := differentiable_LFunctionTrivChar₁ 1
  have hc : ContinuousAt (logDeriv G) 1 :=
    (hd.contDiff.continuous_deriv le_rfl).continuousAt.div hd.continuous.continuousAt
      (by rw [g_one]; exact one_ne_zero)
  have hc0 : ContinuousAt center 0 := by unfold center; fun_prop
  have he : center 0 = 1 := by simp [center]
  have hc' : ContinuousAt (fun a => (logDeriv G (center a)).re) 0 :=
    Complex.continuous_re.continuousAt.comp ((he.symm ▸ hc : ContinuousAt
      (logDeriv G) (center 0)).comp hc0)
  have hp : ContinuousAt (score G) 0 := continuousAt_id.mul hc'
  have hl : ∀ᶠ a : ℝ in nhds 0, -(1/10) < score G a :=
    hp.eventually (lt_mem_nhds (by norm_num [score]))
  have hhi : ∀ᶠ a : ℝ in nhds 0, ‖G (center a)‖ < 2 := by
    have h : ContinuousAt (fun a => ‖G (center a)‖) 0 :=
      (hd.continuous.continuousAt.comp hc0).norm
    exact h.eventually (gt_mem_nhds (by norm_num [he,g_one]))
  obtain ⟨ε,hε,hb⟩ := Metric.eventually_nhds_iff_ball.mp (hl.and hhi)
  refine ⟨ε,hε,?_⟩
  intro a ha hεa
  obtain ⟨h1,h2⟩ := hb a (show a ∈ ball (0:ℝ) ε by simpa [abs_of_pos ha] using hεa)
  rw [(pole ha).1,norm_mul,Complex.norm_real,Real.norm_of_nonneg ha.le] at h2
  refine ⟨h2.le,?_⟩
  unfold score at h1 ⊢
  rw [(pole ha).2,Complex.add_re,← Complex.ofReal_inv,Complex.ofReal_re,mul_add,
    mul_inv_cancel₀ ha.ne'] at h1
  linarith

end BPSW.SievePole

#check @BPSW.SievePole.radius
#print axioms BPSW.SievePole.radius
