import BPSW.SieveLog
import Mathlib.Analysis.Complex.RemovableSingularity

set_option Elab.async false
set_option maxHeartbeats 600000
open Metric

namespace BPSW.SieveDivide

structure Disk (f : ℂ → ℂ) (c : ℂ) (r M : ℝ) : Prop where
  pos : 0 < r
  diff : DifferentiableOn ℂ f (ball c (4*r))
  bounded : ∀ z ∈ closedBall c (3*r), ‖f z‖ ≤ M
  center : f c ≠ 0
  side : ∀ z ∈ ball c r, f z = 0 → z.re ≤ c.re

variable {f : ℂ → ℂ} {c ρ : ℂ} {r M K : ℝ}

theorem divide (h : Disk f c r M) (hρ : ρ ∈ ball c r) (hz : f ρ = 0) :
    ∃ g : ℂ → ℂ, Disk g c r M ∧ 2 * ‖f c‖ ≤ ‖g c‖ ∧
      logDeriv f c = (c-ρ)⁻¹ + logDeriv g c := by
  have hr := h.pos
  let d := dslope f ρ
  let g (z : ℂ) := (↑(2*r) : ℂ) * d z
  have hd : DifferentiableOn ℂ d (ball c (4*r)) :=
    (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds
      (ball_subset_ball (show r ≤ 4*r by linarith) hρ))).mpr h.diff
  have hg : DifferentiableOn ℂ g (ball c (4*r)) := hd.const_mul _
  have he (z : ℂ) : (z-ρ) * d z = f z := by
    simpa [d,smul_eq_mul,hz] using sub_smul_dslope f ρ z
  have hn (z : ℂ) : ‖g z‖ = 2*r*‖d z‖ := by
    unfold g
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  have he' (z : ℂ) : ‖z-ρ‖ * ‖d z‖ = ‖f z‖ := by rw [← norm_mul,he]
  have hc : 2 * ‖f c‖ ≤ ‖g c‖ := by
    rw [hn,← he' c,← mul_assoc]
    have ht : ‖c-ρ‖ < r := by rw [← dist_eq_norm,dist_comm]; exact hρ
    exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  have hc' : g c ≠ 0 := norm_pos_iff.mp
    (lt_of_lt_of_le (mul_pos (by norm_num) (norm_pos_iff.mpr h.center)) hc)
  refine ⟨g,⟨hr,hg,?_,hc',?_⟩,hc,?_⟩
  · intro z hz'
    have hcl := hg.diffContOnCl_ball (closedBall_subset_ball (show 3*r < 4*r by linarith))
    refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hcl ?_
      (by rw [closure_ball c (by positivity : 3*r ≠ 0)]; exact hz')
    intro w hw
    rw [frontier_ball c (by positivity : 3*r ≠ 0)] at hw
    have hu := h.bounded w (sphere_subset_closedBall hw)
    have ht := dist_triangle w ρ c
    rw [mem_sphere] at hw
    have hdist : dist ρ c < r := hρ
    rw [hn]
    refine le_trans ?_ ((he' w).le.trans hu)
    rw [← dist_eq_norm]
    exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  · intro z hm h0
    apply h.side z hm
    have ht : d z = 0 := (mul_eq_zero.mp h0).resolve_left (by exact_mod_cast
      (show 2*r ≠ 0 by positivity))
    rw [← he,ht,mul_zero]
  · have hne : c - ρ ≠ 0 := (mul_ne_zero_iff.mp ((he c).symm ▸ h.center : (c-ρ)*d c ≠ 0)).1
    have hd0 : d c ≠ 0 := fun hh => h.center (by rw [← he,hh,mul_zero])
    have hfun : f = fun z => (z-ρ) * d z := funext fun z => (he z).symm
    have hg' : logDeriv g c = logDeriv d c :=
      logDeriv_const_mul c _ (by exact_mod_cast (show 2*r ≠ 0 by positivity))
    rw [hg',hfun,logDeriv_mul c hne hd0 (by fun_prop)
      (hd.differentiableAt (ball_mem_nhds c (by positivity)))]
    simp [logDeriv_apply,one_div]

private theorem lower_aux (hK : 0 < K) (n : ℕ) (h : Disk f c r M)
    (hk : M ≤ Real.exp K * ‖f c‖) (hn : M < 2^n * ‖f c‖) :
    -(4*K/r) ≤ (logDeriv f c).re := by
  have hr := h.pos
  induction n generalizing f with
  | zero =>
    rw [pow_zero, one_mul] at hn
    exact False.elim (hn.not_ge (h.bounded c (mem_closedBall_self (by positivity))))
  | succ n ih =>
    by_cases hz : ∀ z ∈ ball c r, f z ≠ 0
    · have h0 := SieveLog.cauchy hr hK
        (h.diff.mono (ball_subset_ball (show r ≤ 4*r by linarith))) hz
        (fun z hz' => (h.bounded z (ball_subset_closedBall.trans
          (closedBall_subset_closedBall (by linarith)) hz')).trans hk) 0
      rw [iteratedDeriv_zero] at h0
      norm_num at h0
      have hh := (Complex.abs_re_le_norm (logDeriv f c)).trans h0
      refine le_trans ?_ (abs_le.mp hh).1
      apply le_of_eq
      field_simp
      ring
    · push Not at hz
      obtain ⟨ρ,hρ,hzero⟩ := hz
      obtain ⟨g,hg,hc,he⟩ := divide h hρ hzero
      have hfg : ‖f c‖ ≤ ‖g c‖ := by linarith [norm_nonneg (f c)]
      have hn' : M < 2^n * ‖g c‖ := by
        rw [pow_succ,mul_assoc] at hn
        exact hn.trans_le (mul_le_mul_of_nonneg_left hc (by positivity))
      rw [he,Complex.add_re]
      refine le_add_of_nonneg_of_le ?_ (ih hg
        (hk.trans (mul_le_mul_of_nonneg_left hfg (Real.exp_pos K).le)) hn')
      rw [Complex.inv_re,Complex.sub_re]
      exact div_nonneg (sub_nonneg.mpr (h.side ρ hρ hzero)) (Complex.normSq_nonneg _)

theorem lower (h : Disk f c r M) (hK : 0 < K) (hk : M ≤ Real.exp K * ‖f c‖) :
    -(4*K/r) ≤ (logDeriv f c).re := by
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (M / ‖f c‖) (by norm_num : (1:ℝ) < 2)
  exact lower_aux hK n h hk ((div_lt_iff₀ (norm_pos_iff.mpr h.center)).mp hn)

theorem at_zero (h : Disk f c r M) (hK : 0 < K) (hk : M ≤ Real.exp K * ‖f c‖)
    (hρ : ρ ∈ ball c r) (hz : f ρ = 0) :
    ((c-ρ)⁻¹).re - 4*K/r ≤ (logDeriv f c).re := by
  obtain ⟨g,hg,hc,he⟩ := divide h hρ hz
  have hfg : ‖f c‖ ≤ ‖g c‖ := by linarith [norm_nonneg (f c)]
  rw [he,Complex.add_re,sub_eq_add_neg]
  exact add_le_add le_rfl (lower hg hK
    (hk.trans (mul_le_mul_of_nonneg_left hfg (Real.exp_pos K).le)))

end BPSW.SieveDivide

#check @BPSW.SieveDivide.divide
#check @BPSW.SieveDivide.lower
#check @BPSW.SieveDivide.at_zero
#print axioms BPSW.SieveDivide.divide
#print axioms BPSW.SieveDivide.lower
#print axioms BPSW.SieveDivide.at_zero
