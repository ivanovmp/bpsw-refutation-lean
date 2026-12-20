import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

set_option Elab.async false
set_option maxHeartbeats 600000
open scoped Topology
open Metric

namespace BPSW.SieveLog

variable {f : ℂ → ℂ} {c : ℂ} {r K : ℝ}

private theorem normalized (hr : 0 < r) (hf : DifferentiableOn ℂ f (ball c r))
    (hne : ∀ z ∈ ball c r, f z ≠ 0) :
    ∃ G : ℂ → ℂ, G c = 0 ∧ (∀ z ∈ ball c r, HasDerivAt G (logDeriv f z) z) ∧
      ∀ z ∈ ball c r, f z = f c * Complex.exp (G z) := by
  have hd : DifferentiableOn ℂ (logDeriv f) (ball c r) :=
    (hf.deriv isOpen_ball).div hf hne
  obtain ⟨G,h0,hG⟩ := hd.isExactOn_ball.with_val_at c 0
  refine ⟨G,h0,hG,?_⟩
  let g := fun z => Complex.exp (G z)
  have hg (z) (hz : z ∈ ball c r) : HasDerivAt g (g z * logDeriv f z) z :=
    (hG z hz).cexp
  have hgn (z) (_ : z ∈ ball c r) : g z ≠ 0 := Complex.exp_ne_zero _
  have he : Set.EqOn (logDeriv f) (logDeriv g) (ball c r) := by
    intro z hz
    rw [logDeriv_apply g, (hg z hz).deriv, mul_div_cancel_left₀ _ (hgn z hz)]
  obtain ⟨a,_,ha⟩ := (logDeriv_eqOn_iff hf
    (fun z hz => (hg z hz).differentiableAt.differentiableWithinAt)
    isOpen_ball (convex_ball c r).isPreconnected hgn hne).mp he
  have hac : f c = a := by
    simpa [g,h0] using ha (mem_ball_self hr)
  intro z hz
  rw [hac]
  exact ha hz

/-- The same normalized logarithm controls the center value and all higher moments. -/
theorem cauchy (hr : 0 < r) (hk : 0 < K) (hf : DifferentiableOn ℂ f (ball c r))
    (hne : ∀ z ∈ ball c r, f z ≠ 0)
    (hb : ∀ z ∈ ball c r, ‖f z‖ ≤ Real.exp K * ‖f c‖) (m : ℕ) :
    ‖iteratedDeriv m (logDeriv f) c‖ ≤
      ((m+1).factorial : ℝ) * (2*K) / (r/2)^(m+1) := by
  obtain ⟨G,h0,hG,he⟩ := normalized hr hf hne
  have hd : DifferentiableOn ℂ G (ball c r) :=
    fun z hz => (hG z hz).differentiableAt.differentiableWithinAt
  have ht (z) (hz : z ∈ ball 0 r) : z + c ∈ ball c r := by
    simpa [mem_ball,dist_eq_norm] using hz
  have hp (z) (hz : z ∈ ball 0 r) : (G (z+c)).re ≤ K := by
    have hh := hb _ (ht z hz)
    rw [he _ (ht z hz),norm_mul,Complex.norm_exp,mul_comm] at hh
    exact Real.exp_le_exp.mp (le_of_mul_le_mul_right hh
      (norm_pos_iff.mpr (hne c (mem_ball_self hr))))
  have heq : logDeriv f =ᶠ[nhds c] deriv G := by
    filter_upwards [ball_mem_nhds c hr] with z hz
    exact (hG z hz).deriv.symm
  rw [heq.iteratedDeriv_eq m, ← iteratedDeriv_succ']
  refine Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le _ (by positivity)
    (hd.diffContOnCl_ball (closedBall_subset_ball (by linarith))) ?_
  intro z hz
  have hz0 : ‖z-c‖ = r/2 := mem_sphere_iff_norm.mp hz
  have hd' : DifferentiableOn ℂ (fun u => G (u+c)) (ball 0 r) :=
    hd.comp (differentiableOn_id.add_const c) (fun u hu => ht u hu)
  have hh := Complex.borelCaratheodory_zero hk hd' (fun {u} hu => hp u hu) hr
    (mem_ball_zero_iff.mpr (show ‖z-c‖ < r by linarith)) (by simp [h0])
  rw [sub_add_cancel,hz0] at hh
  refine hh.trans_eq ?_
  field_simp
  ring

end BPSW.SieveLog

#check @BPSW.SieveLog.cauchy
#print axioms BPSW.SieveLog.cauchy
