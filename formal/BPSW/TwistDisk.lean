import BPSW.SieveZero
import Mathlib.Analysis.Calculus.Deriv.Shift

set_option Elab.async false
set_option maxHeartbeats 850000

open Metric

namespace BPSW.TwistDisk

noncomputable def shift (f : ℂ → ℂ) (t : ℝ) (z : ℂ) : ℂ := f (z+(t:ℂ)*Complex.I)

theorem score (f : ℂ → ℂ) (a t : ℝ)
    (hd : DifferentiableAt ℂ f (SieveZero.center a+(t:ℂ)*Complex.I)) :
    SieveZero.score (shift f t) a =
      a * (logDeriv f (SieveZero.center a+(t:ℂ)*Complex.I)).re := by
  have hh := HasDerivAt.comp_add_const (SieveZero.center a) ((t:ℂ)*Complex.I) hd.hasDerivAt
  unfold SieveZero.score
  rw [logDeriv_apply, logDeriv_apply]
  unfold shift
  rw [hh.deriv]

private theorem dist_shift (z c w : ℂ) : dist (z+w) (c+w) = dist z c := by
  simp only [dist_eq_norm]
  congr 1
  ring

theorem test {f : ℂ → ℂ} {a t R K : ℝ} (ha : 0 < a) (hR : 0 < R) (hK : 0 < K)
    (hgap : (101/100)*a < R) (hsize : a*(4*K/R) ≤ 1/100)
    (hd : DifferentiableOn ℂ f (ball (SieveZero.center a+(t:ℂ)*Complex.I) (4*R)))
    (hb : ∀ z ∈ closedBall (SieveZero.center a+(t:ℂ)*Complex.I) (3*R),
      ‖f z‖ ≤ Real.exp K * ‖f (SieveZero.center a+(t:ℂ)*Complex.I)‖)
    (hnz : ∀ z : ℂ, 1 < z.re → f z ≠ 0) : SieveZero.Test (shift f t) a := by
  let c := SieveZero.center a
  let w := (t:ℂ)*Complex.I
  let M := Real.exp K * ‖f (c+w)‖
  have hre (z : ℂ) : (z+w).re = z.re := by simp [w, Complex.add_re, Complex.mul_re]
  have hc : 1 < c.re := by
    simp only [c, SieveZero.center, Complex.add_re, Complex.one_re, Complex.ofReal_re]
    linarith only [ha]
  have hDisk : SieveDivide.Disk (shift f t) c R M := by
    refine ⟨hR, ?_, ?_, hnz (c+w) (by rwa [hre]), ?_⟩
    · intro z hz
      have hz' : z+w ∈ ball (c+w) (4*R) := by
        rw [mem_ball, dist_shift]
        exact mem_ball.mp hz
      have hfAt := (hd _ hz').differentiableAt (isOpen_ball.mem_nhds hz')
      exact (HasDerivAt.comp_add_const z w hfAt.hasDerivAt).differentiableAt.differentiableWithinAt
    · intro z hz
      have hz' : z+w ∈ closedBall (c+w) (3*R) := by
        rw [mem_closedBall, dist_shift]
        exact mem_closedBall.mp hz
      exact hb _ hz'
    · intro z _ hzero
      have hz : z.re ≤ 1 := le_of_not_gt fun h => hnz (z+w) (by rwa [hre]) hzero
      exact hz.trans hc.le
  exact SieveZero.test hDisk ha (by linarith only [hgap]) hK le_rfl hsize

end BPSW.TwistDisk

#check @BPSW.TwistDisk.score
#check @BPSW.TwistDisk.test
#print axioms BPSW.TwistDisk.score
#print axioms BPSW.TwistDisk.test