import BPSW.TwistStrip
import BPSW.TwistRegular

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.TwistBoth


open DirichletCharacter BPSW.SieveZero BPSW.TwistRange BPSW.TwistZero
open BPSW.TwistRegular BPSW.TwistStrip

variable {U : ℕ} {a R K M T ε η C : ℝ} {z : ℂ}

def Local (η C : ℝ) : Prop := ∀ w : ℂ, ‖w-1‖ < η →
  G w ≠ 0 ∧ ‖logDeriv G w‖ ≤ C ∧ ‖Z w‖ ≤ C

theorem zeta (p : Params a R K M) (g : TwistZero.All U R M T)
    (hr : Pole ε) (he : 5*R ≤ ε) (hf : Free U a) (hu : 1 ≤ U)
    (hl : Local η C) (hη : 5*R ≤ η)
    (hz : |z.re-1| ≤ 2*(a/2000)) (ht : |z.im| ≤ T) :
    G z ≠ 0 ∧ ‖logDeriv G z‖ ≤ max C (R⁻¹ + 8*K/(16*(a/2000))) ∧
      ‖Z z‖ ≤ max C (M + R⁻¹) := by
  by_cases h : 4*R ≤ |z.im|
  · have hh := TwistStrip.bound p g hr he hf hu
      (χ := (1 : DirichletCharacter ℂ 1)) (by exact conductor_one) hz ht (Or.inr h)
    rw [LFunction_modOne_eq] at hh
    have hu : R ≤ ‖z-1‖ := by
      have hi := Complex.abs_im_le_norm (z-1)
      rw [Complex.sub_im,Complex.one_im,sub_zero] at hi
      linarith only [hi,h,p.hr]
    have hn := norm_pos_iff.mp (p.hr.trans_le hu)
    have hne := sub_ne_zero.mp hn
    have hi : ‖(z-1)⁻¹‖ ≤ R⁻¹ := by
      rw [norm_inv,← one_div,← one_div R]
      exact one_div_le_one_div_of_le p.hr hu
    rw [G_apply hne,logDeriv_G hne hh.1,Z_apply hne]
    exact ⟨mul_ne_zero hn hh.1,le_max_of_le_right ((norm_add_le _ _).trans
      (add_le_add hi hh.2.2)),le_max_of_le_right ((norm_sub_le _ _).trans
      (add_le_add hh.2.1 hi))⟩
  have hh : ‖z-1‖ < η := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
    rw [Complex.sub_re,Complex.one_re,Complex.sub_im,Complex.one_im,sub_zero]
    linarith only [hη,h,hz,p.gap,p.small.pos]
  obtain ⟨hn,h1,h2⟩ := hl z hh
  exact ⟨hn,le_max_of_le_left h1,le_max_of_le_left h2⟩

end BPSW.TwistBoth

#check @BPSW.TwistBoth.zeta
#print axioms BPSW.TwistBoth.zeta
