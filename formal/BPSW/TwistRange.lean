import BPSW.TwistInverse
import BPSW.TwistDisk
import BPSW.SievePage

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.TwistRange


open DirichletCharacter BPSW.SieveZero BPSW.SievePage Metric

def Growth (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (R M T : ℝ) :=
  ∀ z : ℂ, |z.re-1| ≤ 4*R → |z.im| ≤ 2*T+3*R →
    (χ ≠ 1 ∨ R ≤ ‖z-1‖) → ‖LFunction χ z‖ ≤ M

structure Params (a R K M : ℝ) : Prop where
  small : SievePage.Small a
  inner : SievePage.Small (a/2000)
  hr : 0 < R
  hk : 0 < K
  gap : (101/100)*a < R
  size : a*(4*K/R) ≤ 1/100
  fee : 2*M ≤ (a/2000)*Real.exp K

variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} {a R K M T t : ℝ}

theorem ratio (χ : DirichletCharacter ℂ q) (hs : SievePage.Small a) (h : 2*M ≤ a*Real.exp K)
    (t : ℝ) : M ≤ Real.exp K * ‖LFunction χ (center a+t*Complex.I)‖ := by
  let z := center a+t*Complex.I
  have he : z.re = 1+a := by simp [z,center]
  have hi := TwistInverse.lower χ (show 1 < z.re by rw [he]; linarith only [hs.pos])
  rw [he,Complex.ofReal_add,Complex.ofReal_one] at hi
  change 1 ≤ ‖LFunction χ z‖ * ‖riemannZeta (center a)‖ at hi
  have hl : a ≤ 2 * ‖LFunction χ z‖ := by
    linarith only [mul_le_mul_of_nonneg_left hi hs.pos.le,
      mul_le_mul_of_nonneg_left hs.zeta (norm_nonneg (LFunction χ z))]
  change M ≤ Real.exp K * ‖LFunction χ z‖
  linarith only [h,mul_le_mul_of_nonneg_left hl (Real.exp_pos K).le]

theorem sides {z : ℂ} (ha : 0 < a) (ha' : a ≤ R)
    (ht : |t| ≤ 2*T) (hz : z ∈ closedBall (center a+t*Complex.I) (3*R)) :
    |z.re-1| ≤ 4*R ∧ |z.im| ≤ 2*T+3*R ∧ |t| ≤ ‖z-1‖ + 3*R := by
  have hu := mem_closedBall_iff_norm.mp hz
  have hs := abs_le.mp ((Complex.abs_re_le_norm _).trans hu)
  have hi := abs_le.mp ((Complex.abs_im_le_norm _).trans hu)
  have hv := abs_le.mp (Complex.abs_im_le_norm (z-1))
  simp [center] at hs hi hv
  obtain ⟨hl,hr⟩ := abs_le.mp ht
  exact ⟨abs_le.mpr ⟨by linarith,by linarith⟩,abs_le.mpr ⟨by linarith,by linarith⟩,
    abs_le.mpr ⟨by linarith,by linarith⟩⟩

theorem test (p : Params a R K M) (g : Growth q χ R M T) (ht : |t| ≤ 2*T)
    (hc : χ ≠ 1 ∨ 4*R ≤ |t|) : Test (TwistDisk.shift (LFunction χ) t) a := by
  have ha := p.small.pos
  have ha' : a ≤ R := by linarith only [p.gap,ha]
  refine TwistDisk.test ha p.hr p.hk p.gap p.size ?_ ?_ ?_
  · intro z hz
    refine (differentiableAt_LFunction χ z ?_).differentiableWithinAt
    rcases hc with h | h
    · exact Or.inr h
    left
    intro he
    subst z
    have hu := (Complex.abs_im_le_norm _).trans_lt (mem_ball_iff_norm.mp hz)
    simp [center] at hu
    exact h.not_gt hu
  · intro z hz
    obtain ⟨h₁,h₂,h₃⟩ := sides ha ha' ht hz
    refine (g z h₁ h₂ (hc.imp_right (by intro h; linarith))).trans (ratio χ p.small ?_ t)
    linarith only [p.fee,mul_pos ha (Real.exp_pos K)]
  · intro z hz
    rw [LFunction_eq_LSeries χ hz]
    exact LSeries_ne_zero_of_one_lt_re χ hz

end BPSW.TwistRange

#check @BPSW.TwistRange.ratio
#check @BPSW.TwistRange.sides
#check @BPSW.TwistRange.test
#print axioms BPSW.TwistRange.ratio
#print axioms BPSW.TwistRange.sides
#print axioms BPSW.TwistRange.test
