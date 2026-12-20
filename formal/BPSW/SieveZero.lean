import BPSW.SieveDivide

set_option Elab.async false
set_option maxHeartbeats 600000
open Metric BPSW.SieveDivide

namespace BPSW.SieveZero

noncomputable def center (a : ℝ) : ℂ := 1 + ↑a

noncomputable def score (f : ℂ → ℂ) (a : ℝ) := a * (logDeriv f (center a)).re

def Near (f : ℂ → ℂ) (a : ℝ) := ∃ z ∈ closedBall (1:ℂ) (a/100), f z = 0

structure Test (f : ℂ → ℂ) (a : ℝ) : Prop where
  lower : -(1/100) ≤ score f a
  zero : Near f a → 95/100 ≤ score f a

variable {a r M K : ℝ} {f : ℂ → ℂ} {ρ : ℂ}

theorem dist_one (ha : 0 < a) : dist (center a) 1 = a := by
  simp [center,dist_eq_norm,abs_of_pos ha]

private theorem near_bound (ha : 0 < a) (hρ : ρ ∈ closedBall (1:ℂ) (a/100)) :
    96/100 ≤ a * ((center a-ρ)⁻¹).re := by
  have ht := mem_closedBall.mp hρ
  have hu : ‖center a-ρ‖ ≤ a + a/100 := by
    rw [← dist_eq_norm]
    exact (dist_triangle_right _ _ _).trans (add_le_add (dist_one ha).le ht)
  have hl : 99/100 * a ≤ (center a-ρ).re := by
    rw [dist_eq_norm] at ht
    have hh := (Complex.re_le_norm (ρ-1)).trans ht
    simp only [center,Complex.sub_re,Complex.add_re,Complex.one_re,Complex.ofReal_re] at hh ⊢
    linarith
  have hp : 0 < ‖center a-ρ‖ :=
    lt_of_lt_of_le (by positivity : 0 < 99/100*a)
      (hl.trans (Complex.re_le_norm _))
  rw [Complex.inv_re,Complex.normSq_eq_norm_sq,← mul_div_assoc,le_div_iff₀ (by positivity)]
  have he := pow_le_pow_left₀ hp.le hu 2
  nlinarith only [he,mul_le_mul_of_nonneg_left hl ha.le,sq_nonneg a]

theorem test (h : Disk f (center a) r M) (ha : 0 < a) (har : a+a/100 < r)
    (hK : 0 < K) (hk : M ≤ Real.exp K * ‖f (center a)‖)
    (hsize : a * (4*K/r) ≤ 1/100) : Test f a := by
  constructor
  · have hh := mul_le_mul_of_nonneg_left (lower h hK hk) ha.le
    unfold score
    linarith
  · rintro ⟨z,hz,h0⟩
    have hz' : z ∈ ball (center a) r := by
      rw [mem_ball,dist_comm]
      exact lt_of_le_of_lt ((dist_triangle_right _ _ _).trans
        (add_le_add (dist_one ha).le (mem_closedBall.mp hz))) har
    have hh := mul_le_mul_of_nonneg_left (at_zero h hK hk hz' h0) ha.le
    unfold score
    linarith only [hh,hsize,near_bound ha hz]

theorem nonreal {g : ℂ → ℂ} {p : ℝ} (hf : Test f a) (hg : Test g a)
    (hp : -(11/10) ≤ p) (h : 3*p + 4*score f a + score g a ≤ 0) : ¬Near f a := by
  intro hn
  linarith only [hf.zero hn,hg.lower,hp,h]

theorem unique {g j : ℂ → ℂ} {p : ℝ} (hf : Test f a) (hg : Test g a) (hj : Test j a)
    (hp : -(11/10) ≤ p) (h : p + score f a + score g a + score j a ≤ 0) :
    Near f a → ¬Near g a := by
  intro hn hm
  linarith only [hf.zero hn,hg.zero hm,hj.lower,hp,h]

/-- At the center of the prime window use a different radius and a new growth ratio. -/
theorem moment (hn : ¬Near f a) {δ : ℝ} (hd : 0 < δ) (hr : 0 < r)
    (hδ : r + δ ≤ a/100) (hK : 0 < K)
    (hf : DifferentiableOn ℂ f (ball (center δ) r))
    (hb : ∀ z ∈ ball (center δ) r, ‖f z‖ ≤ Real.exp K * ‖f (center δ)‖) (m : ℕ) :
    ‖iteratedDeriv m (logDeriv f) (center δ)‖ ≤
      ((m+1).factorial : ℝ) * (2*K) / (r/2)^(m+1) := by
  refine SieveLog.cauchy hr hK hf ?_ hb m
  intro z hz h0
  apply hn
  refine ⟨z,mem_closedBall.mpr ?_,h0⟩
  exact (dist_triangle z (center δ) 1).trans
    ((add_le_add (mem_ball.mp hz).le (dist_one hd).le).trans hδ)

end BPSW.SieveZero

#check @BPSW.SieveZero.dist_one
#check @BPSW.SieveZero.test
#check @BPSW.SieveZero.nonreal
#check @BPSW.SieveZero.unique
#check @BPSW.SieveZero.moment
#print axioms BPSW.SieveZero.dist_one
#print axioms BPSW.SieveZero.test
#print axioms BPSW.SieveZero.nonreal
#print axioms BPSW.SieveZero.unique
#print axioms BPSW.SieveZero.moment
