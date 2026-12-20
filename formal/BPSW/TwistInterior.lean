import BPSW.SieveLog

set_option Elab.async false
set_option maxHeartbeats 850000

open Metric

namespace BPSW.TwistInterior

private theorem normalized {f : ℂ → ℂ} {c : ℂ} {r : ℝ} (hr : 0 < r)
    (hf : DifferentiableOn ℂ f (ball c r)) (hne : ∀ z ∈ ball c r, f z ≠ 0) :
    ∃ G : ℂ → ℂ, G c = 0 ∧ (∀ z ∈ ball c r, HasDerivAt G (logDeriv f z) z) ∧
      ∀ z ∈ ball c r, f z = f c * Complex.exp (G z) := by
  have hd : DifferentiableOn ℂ (logDeriv f) (ball c r) :=
    (hf.deriv isOpen_ball).div hf hne
  obtain ⟨G, h0, hG⟩ := hd.isExactOn_ball.with_val_at c 0
  refine ⟨G, h0, hG, ?_⟩
  let g := fun z => Complex.exp (G z)
  have hg (z : ℂ) (hz : z ∈ ball c r) : HasDerivAt g (g z * logDeriv f z) z :=
    (hG z hz).cexp
  have hgn (z : ℂ) (_ : z ∈ ball c r) : g z ≠ 0 := Complex.exp_ne_zero _
  have he : Set.EqOn (logDeriv f) (logDeriv g) (ball c r) := by
    intro z hz
    rw [logDeriv_apply g, (hg z hz).deriv, mul_div_cancel_left₀ _ (hgn z hz)]
  obtain ⟨a, _, ha⟩ := (logDeriv_eqOn_iff hf
    (fun z hz => (hg z hz).differentiableAt.differentiableWithinAt)
    isOpen_ball (convex_ball c r).isPreconnected hgn hne).mp he
  have hac : f c = a := by
    simpa [g, h0] using ha (mem_ball_self hr)
  intro z hz
  rw [hac]
  exact ha hz

theorem bound {f : ℂ → ℂ} {c : ℂ} {r K : ℝ} (hr : 0 < r) (hk : 0 < K)
    (hf : DifferentiableOn ℂ f (ball c r))
    (hne : ∀ z ∈ ball c r, f z ≠ 0)
    (hb : ∀ z ∈ ball c r, ‖f z‖ ≤ Real.exp K * ‖f c‖)
    {z : ℂ} (hz : z ∈ closedBall c (r/4)) :
    ‖logDeriv f z‖ ≤ 8*K/r := by
  obtain ⟨G, h0, hG, he⟩ := normalized hr hf hne
  have hd : DifferentiableOn ℂ G (ball c r) :=
    fun w hw => (hG w hw).differentiableAt.differentiableWithinAt
  have hshift (u : ℂ) (hu : u ∈ ball 0 r) : u+c ∈ ball c r := by
    simpa [mem_ball, dist_eq_norm] using hu
  have hRe (u : ℂ) (hu : u ∈ ball 0 r) : (G (u+c)).re ≤ K := by
    have hh := hb _ (hshift u hu)
    rw [he _ (hshift u hu), norm_mul, Complex.norm_exp, mul_comm] at hh
    exact Real.exp_le_exp.mp (le_of_mul_le_mul_right hh
      (norm_pos_iff.mpr (hne c (mem_ball_self hr))))
  have hd' : DifferentiableOn ℂ (fun u => G (u+c)) (ball 0 r) :=
    hd.comp (differentiableOn_id.add_const c) (fun u hu => hshift u hu)
  have hNorm (w : ℂ) (hw : dist w c ≤ r/2) : ‖G w‖ ≤ 2*K := by
    have hw' : ‖w-c‖ ≤ r/2 := by simpa only [dist_eq_norm] using hw
    have hh := Complex.borelCaratheodory_zero hk hd' (fun {u} hu => hRe u hu) hr
      (mem_ball_zero_iff.mpr (show ‖w-c‖ < r by linarith only [hw', hr])) (by simp [h0])
    rw [sub_add_cancel] at hh
    refine hh.trans ((div_le_iff₀ (by linarith only [hw', hr])).mpr ?_)
    exact mul_le_mul_of_nonneg_left (by linarith only [hw']) (by positivity)
  have hNear (w : ℂ) (hw : w ∈ closedBall z (r/4)) : dist w c ≤ r/2 := calc
    _ ≤ dist w z + dist z c := dist_triangle _ _ _
    _ ≤ r/4+r/4 := add_le_add (mem_closedBall.mp hw) (mem_closedBall.mp hz)
    _ = _ := by ring
  have hSub : closedBall z (r/4) ⊆ ball c r := fun w hw =>
    mem_ball.mpr ((hNear w hw).trans_lt (by linarith only [hr]))
  have hz' : z ∈ ball c r :=
    mem_ball.mpr ((mem_closedBall.mp hz).trans_lt (by linarith only [hr]))
  rw [← (hG z hz').deriv]
  calc
    _ ≤ (2*K)/(r/4) := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
      (by positivity) (hd.diffContOnCl_ball hSub)
      (fun w hw => hNorm w (hNear w (mem_closedBall.mpr (mem_sphere.mp hw).le)))
    _ = _ := by rw [div_div_eq_mul_div]; congr 1; ring

end BPSW.TwistInterior

#check @BPSW.TwistInterior.bound
#print axioms BPSW.TwistInterior.bound