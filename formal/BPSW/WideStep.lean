import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

set_option Elab.async false
set_option maxHeartbeats 650000

namespace BPSW.WideStep

noncomputable def f (z : ℂ) (x : ℝ) : ℂ := Complex.exp (-z * ↑(Real.log x))

noncomputable def scale (M : ℝ) : ℝ := Real.exp (-(1/2)*Real.log M)

theorem norm {z : ℂ} {M x : ℝ} (hz : 1/2 < z.re) (hM : 1 ≤ M) (hx : M ≤ x) :
    ‖f z x‖ ≤ scale M := by
  have hM₀ : 0 < M := lt_of_lt_of_le zero_lt_one hM
  have hlog : 0 ≤ Real.log x := Real.log_nonneg (hM.trans hx)
  rw [f, scale, Complex.norm_exp, Complex.mul_re, Complex.neg_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero]
  exact Real.exp_le_exp.mpr (calc
    _ ≤ -(1/2)*Real.log x := mul_le_mul_of_nonneg_right (neg_le_neg hz.le) hlog
    _ ≤ _ := mul_le_mul_of_nonpos_left (Real.log_le_log hM₀ hx) (by norm_num))

private theorem diff (z : ℂ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (f z) (-z * f z x / (x : ℂ)) x := by
  have he : -z * f z x / (x : ℂ) = f z x * (-z * (↑(x⁻¹) : ℂ)) := by
    rw [Complex.ofReal_inv, div_eq_mul_inv]
    ring
  rw [he]
  exact (((Real.hasDerivAt_log hx.ne').ofReal_comp).const_mul (-z)).cexp

private theorem diff_norm {z : ℂ} {M x : ℝ} (hz : 1/2 < z.re) (hM : 1 ≤ M) (h : M ≤ x) :
    ‖deriv (f z) x‖ ≤ ‖z‖ * scale M / M := by
  have hM₀ : 0 < M := lt_of_lt_of_le zero_lt_one hM
  have hx : 0 < x := hM₀.trans_le h
  rw [(diff z hx).deriv, norm_div, norm_mul, norm_neg, Complex.norm_real,
    Real.norm_of_nonneg hx.le]
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (norm hz hM h) (norm_nonneg _))
    hx.le).trans (div_le_div_of_nonneg_left (by unfold scale; positivity) hM₀ h)

private theorem reg_diff (z : ℂ) (y : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun u : ℝ => (u : ℂ)*f z u + (u : ℂ)*((z-1)*f z y))
      ((z-1)*(f z y-f z x)) x := by
  have hi : HasDerivAt (fun u : ℝ => (u : ℂ)) 1 x := by
    simpa only [Complex.ofReal_one] using (hasDerivAt_id' x).ofReal_comp
  have hxC : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have he : (z-1)*(f z y-f z x) =
      (1*f z x + (x : ℂ)*(-z*f z x/(x : ℂ))) + 1*((z-1)*f z y) := by
    field_simp [hxC]
    ring
  rw [he]
  exact (hi.mul (diff z hx)).add (hi.mul_const ((z-1)*f z y))

theorem bounds {z : ℂ} {M n : ℝ} (hz : 1/2 < z.re) (hM : 1 ≤ M) (hn : M ≤ n) :
    ‖f z n - f z (n+1)‖ ≤ ‖z‖ * scale M / M ∧
    ‖(↑(n+1) : ℂ)*f z (n+1) - (n : ℂ)*f z n + (z-1)*f z (n+1)‖ ≤
      ‖z-1‖*(‖z‖*scale M/M) := by
  let L : ℝ := ‖z‖*scale M/M
  have hL : 0 ≤ L := by unfold L scale; positivity
  have hs : Convex ℝ (Set.Icc n (n+1)) := convex_Icc _ _
  have hnle : n ≤ n+1 := by linarith
  have hleft : n ∈ Set.Icc n (n+1) := ⟨le_rfl, hnle⟩
  have hright : n+1 ∈ Set.Icc n (n+1) := ⟨hnle, le_rfl⟩
  have hx₀ (x : ℝ) (hx : x ∈ Set.Icc n (n+1)) : 0 < x :=
    (zero_lt_one.trans_le hM).trans_le (hn.trans hx.1)
  have hLip (x : ℝ) (hx : x ∈ Set.Icc n (n+1)) : ‖f z (n+1)-f z x‖ ≤ L := by
    have h := hs.norm_image_sub_le_of_norm_deriv_le
      (fun u hu => (diff z (hx₀ u hu)).differentiableAt)
      (fun u hu => diff_norm hz hM (hn.trans hu.1)) hx hright
    refine h.trans (mul_le_of_le_one_right hL ?_)
    rw [Real.norm_of_nonneg (sub_nonneg.mpr hx.2)]
    linarith only [hx.1]
  constructor
  · rw [norm_sub_rev]
    exact hLip n hleft
  · let g (x : ℝ) : ℂ := (x : ℂ)*f z x + (x : ℂ)*((z-1)*f z (n+1))
    have hg (x : ℝ) (hx : x ∈ Set.Icc n (n+1)) :
        HasDerivAt g ((z-1)*(f z (n+1)-f z x)) x :=
      reg_diff z (n+1) (hx₀ x hx)
    have hinc : ‖g (n+1)-g n‖ ≤ ‖z-1‖*L := by
      have h := hs.norm_image_sub_le_of_norm_deriv_le
        (fun x hx => (hg x hx).differentiableAt)
        (fun x hx => by
          rw [(hg x hx).deriv, norm_mul]
          exact mul_le_mul_of_nonneg_left (hLip x hx) (norm_nonneg _))
        hleft hright
      simpa only [show n+1-n = 1 by ring, norm_one, mul_one] using h
    convert hinc using 1
    congr 1
    unfold g
    push_cast
    ring

end BPSW.WideStep

#check @BPSW.WideStep.norm
#check @BPSW.WideStep.bounds
#print axioms BPSW.WideStep.norm
#print axioms BPSW.WideStep.bounds
