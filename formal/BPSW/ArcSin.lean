import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

set_option Elab.async false
set_option maxHeartbeats 650000

open scoped BigOperators

namespace BPSW.ArcSin

private noncomputable def base (θ : ℝ) : ℂ :=
  Complex.exp (Complex.I * (↑(2*Real.pi*θ : ℝ) : ℂ))

private theorem base_norm (θ : ℝ) : ‖base θ‖ = 1 :=
  Complex.norm_exp_I_mul_ofReal _

private theorem eq_pow (θ : ℝ) (j : ℕ) :
    Complex.exp (2*(Real.pi:ℂ)*Complex.I*(θ:ℂ)*(j:ℂ)) = base θ ^ j := by
  rw [base, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

private theorem distance {θ : ℝ} (hθ : |θ| ≤ 1/2) : 4*|θ| ≤ ‖base θ - 1‖ := by
  have he : |2*Real.pi*θ/2| = Real.pi*|θ| := by
    rw [show 2*Real.pi*θ/2 = Real.pi*θ by ring, abs_mul, abs_of_pos Real.pi_pos]
  have hpi : |2*Real.pi*θ/2| ≤ Real.pi / 2 := by
    rw [he, show Real.pi/2 = Real.pi*(1/2) by ring]
    exact mul_le_mul_of_nonneg_left hθ Real.pi_pos.le
  have hs : 2*|θ| ≤ |Real.sin (2*Real.pi*θ/2)| := calc
    _ = 2/Real.pi * |2*Real.pi*θ/2| := by
      rw [he, ← mul_assoc, div_mul_cancel₀ _ Real.pi_pos.ne']
    _ ≤ _ := Real.mul_abs_le_abs_sin hpi
  rw [base, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul, abs_of_nonneg
    (by norm_num : (0:ℝ) ≤ 2)]
  calc
    _ = 2*(2*|θ|) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hs (by norm_num)

theorem length (θ : ℝ) (L : ℕ) :
    ‖∑ j ∈ Finset.range L, Complex.exp (2*(Real.pi:ℂ)*Complex.I*(θ:ℂ)*(j:ℂ))‖ ≤ (L:ℝ) := by
  simp_rw [eq_pow]
  calc
    _ ≤ ∑ j ∈ Finset.range L, ‖base θ ^ j‖ := norm_sum_le _ _
    _ = _ := by simp only [norm_pow, base_norm, one_pow, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, mul_one]

theorem weighted {θ : ℝ} (hθ : |θ| ≤ 1/2) (L : ℕ) :
    2*|θ| * ‖∑ j ∈ Finset.range L, Complex.exp (2*(Real.pi:ℂ)*Complex.I*(θ:ℂ)*(j:ℂ))‖ ≤ 1 := by
  simp_rw [eq_pow]
  let S : ℂ := ∑ j ∈ Finset.range L, base θ ^ j
  change 2*|θ| * ‖S‖ ≤ 1
  have hg := congrArg norm (geom_sum_mul (base θ) L)
  change ‖S * (base θ - 1)‖ = ‖base θ ^ L - 1‖ at hg
  rw [norm_mul] at hg
  have htwo : ‖base θ ^ L - 1‖ ≤ 2 := by
    have hh := norm_sub_le (base θ ^ L) (1:ℂ)
    simpa only [norm_pow, base_norm, one_pow, norm_one, one_add_one_eq_two] using hh
  have hbound : ‖S‖ * (4*|θ|) ≤ 2 :=
    (mul_le_mul_of_nonneg_left (distance hθ) (norm_nonneg _)).trans (hg.le.trans htwo)
  calc
    _ = (‖S‖ * (4*|θ|))/2 := by ring
    _ ≤ _ := by
      apply (div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
      simpa only [one_mul] using hbound

end BPSW.ArcSin

#check @BPSW.ArcSin.length
#check @BPSW.ArcSin.weighted
#print axioms BPSW.ArcSin.length
#print axioms BPSW.ArcSin.weighted
