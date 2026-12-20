import BPSW.TwistTarget
import BPSW.PerronMove

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.BalanceStrip


open DirichletCharacter BPSW.TwistRegular BPSW.TwistTarget
variable {b D q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} {A : ℂ → ℂ} {z : ℂ}

noncomputable def series (χ : DirichletCharacter ℂ q) (A : ℂ → ℂ) (z : ℂ) : ℂ :=
  if χ = 1 then -logDeriv G z - A z * Z z - dslope A 1 z
  else -logDeriv (LFunction χ) z - A z * LFunction χ z

structure Poly (D b : ℕ) (χ : DirichletCharacter ℂ q) (A : ℂ → ℂ) : Prop where
  diff : Differentiable ℂ A
  one : χ = 1 → A 1 = 1
  norm : ∀ z : ℂ, |z.re-1| ≤ 2*TwistPrice.width D b → ‖A z‖ ≤ (b:ℝ)
  slope : ∀ z : ℂ, |z.re-1| ≤ 2*TwistPrice.width D b → ‖dslope A 1 z‖ ≤ (b:ℝ)

theorem right (hχ : χ.IsPrimitive) (hA : Poly D b χ A) (hz : 1 < z.re) :
    series χ A z = -logDeriv (LFunction χ) z - A z * LFunction χ z := by
  by_cases he : χ = 1
  · have hn : z ≠ 1 := fun h => by simp [h] at hz
    rw [series,if_pos he,TwistZero.principal hχ he,
      logDeriv_G hn (riemannZeta_ne_zero_of_one_lt_re hz),Z_apply hn,dslope_of_ne _ hn,
      slope_def_field,hA.one he,div_eq_mul_inv]
    ring
  rw [series,if_neg he]

private theorem diff_log {F : ℂ → ℂ} (h : Differentiable ℂ F) (hn : F z ≠ 0) :
    DifferentiableAt ℂ (logDeriv F) z := by
  have hd := differentiableOn_univ.mp (h.differentiableOn.deriv isOpen_univ)
  exact (hd z).div (h z) hn

theorem bound (hb : 2 ≤ b) (h : Control D b) (hq : q ≤ b^64)
    (hχ : χ.IsPrimitive) (hA : Poly D b χ A) (hz : z ∈ Strip D b) :
    DifferentiableAt ℂ (series χ A) z ∧ ‖series χ A z‖ ≤ 3*(b:ℝ)^4 := by
  have hb' : (2:ℝ) ≤ b := by exact_mod_cast hb
  have hb₁ : (1:ℝ) ≤ b := by linarith
  have h₁ : (b:ℝ) ≤ (b:ℝ)^4 := by
    simpa only [pow_one] using pow_le_pow_right₀ hb₁ (by decide : 1 ≤ 4)
  have h₃ : (b:ℝ)^3 ≤ (b:ℝ)^4 := pow_le_pow_right₀ hb₁ (by decide)
  unfold series
  by_cases he : χ = 1
  · obtain ⟨hne,hlog,hZ⟩ := (h z hz).1
    have hd : Differentiable ℂ (dslope A 1) := differentiableOn_univ.mp
      ((Complex.differentiableOn_dslope (Filter.univ_mem : (Set.univ : Set ℂ) ∈ nhds (1:ℂ))).mpr
        hA.diff.differentiableOn)
    simp only [if_pos he]
    refine ⟨(((diff_log (differentiable_LFunctionTrivChar₁ 1) hne).neg).sub
      ((hA.diff z).mul (differentiable_Z z))).sub (hd z),?_⟩
    refine (norm_sub_le _ _).trans ((add_le_add (norm_sub_le _ _) (hA.slope z hz.1)).trans ?_)
    rw [norm_neg,norm_mul]
    have hmul := mul_le_mul (hA.norm z hz.1) hZ (norm_nonneg _) (Nat.cast_nonneg _)
    nlinarith only [hlog,hmul,h₁,h₃]
  obtain ⟨hne,hL,hlog⟩ := (h z hz).2 q hq χ hχ he
  have hd := differentiable_LFunction he
  simp only [if_neg he]
  refine ⟨(diff_log hd hne).neg.sub ((hA.diff z).mul (hd z)),?_⟩
  refine (norm_sub_le _ _).trans ?_
  rw [norm_neg,norm_mul]
  have hmul := mul_le_mul (hA.norm z hz.1) hL (norm_nonneg _) (Nat.cast_nonneg _)
  nlinarith only [hlog,hmul,h₁,h₃]

theorem box {t : ℝ} (hb : 2 ≤ b) (h : Control D b) (hq : q ≤ b^64)
    (hχ : χ.IsPrimitive) (hA : Poly D b χ A) (hw : 1/(b:ℝ) ≤ TwistPrice.width D b)
    (ht : (b:ℝ)^300 + |t| ≤ height b) :
    PerronMove.Box (fun z => series χ A (z-t*Complex.I)) (1-TwistPrice.width D b)
      (1+1/(b:ℝ)) ((b:ℝ)^300) (3*(b:ℝ)^4) := by
  intro z hl hu hi
  have hz : z-t*Complex.I ∈ Strip D b := by
    have hw₀ : 0 ≤ TwistPrice.width D b := (by positivity : 0 ≤ 1/(b:ℝ)).trans hw
    constructor
    · simp only [Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,
        Complex.I_im,mul_zero,zero_mul,sub_zero]
      exact abs_le.mpr ⟨by linarith,by linarith⟩
    simp only [Complex.sub_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,
      Complex.I_im,mul_one,zero_mul,add_zero]
    exact (abs_sub _ _).trans ((add_le_add hi le_rfl).trans ht)
  obtain ⟨hd,hb'⟩ := bound hb h hq hχ hA hz
  exact ⟨hd.comp z (differentiableAt_id.sub_const _),hb'⟩

end BPSW.BalanceStrip

#check @BPSW.BalanceStrip.right
#check @BPSW.BalanceStrip.bound
#check @BPSW.BalanceStrip.box
#print axioms BPSW.BalanceStrip.right
#print axioms BPSW.BalanceStrip.bound
#print axioms BPSW.BalanceStrip.box
