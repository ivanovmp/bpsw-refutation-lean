import BPSW.ArcFejer

set_option Elab.async false
set_option maxHeartbeats 650000

open scoped BigOperators

namespace BPSW.ArcPeriod

theorem add_one (m : ℕ) (θ : ℝ) : ArcFejer.L m (θ+1) = ArcFejer.L m θ := by
  let k := 2*(Real.pi:ℂ)*Complex.I
  have he (j : ℕ) : Complex.exp (k*((θ+1:ℝ):ℂ)*(j:ℂ)) =
      Complex.exp (k*(θ:ℂ)*(j:ℂ)) := by
    rw [Complex.ofReal_add, Complex.ofReal_one,
      show k*((θ:ℂ)+1)*(j:ℂ) = k*(θ:ℂ)*(j:ℂ) + (j:ℂ)*k by ring,
      Complex.exp_add]
    change Complex.exp (k*(θ:ℂ)*(j:ℂ)) *
      Complex.exp ((j:ℂ)*(2*(Real.pi:ℂ)*Complex.I)) = _
    rw [Complex.exp_nat_mul_two_pi_mul_I, mul_one]
  unfold ArcFejer.L
  change ‖∑ j ∈ Finset.range m, Complex.exp (k*((θ+1:ℝ):ℂ)*(j:ℂ))‖^2 / (m:ℝ) =
    ‖∑ j ∈ Finset.range m, Complex.exp (k*(θ:ℂ)*(j:ℂ))‖^2 / (m:ℝ)
  simp only [he]

theorem sub_one (m : ℕ) (θ : ℝ) : ArcFejer.L m (θ-1) = ArcFejer.L m θ := by
  simpa only [sub_add_cancel] using (add_one m (θ-1)).symm

private theorem shifted_bound (m : ℕ) {θ φ : ℝ}
    (h : |θ| ≤ 2*|φ|) (hφ : |φ| ≤ 1/2) (he : ArcFejer.L m θ = ArcFejer.L m φ) :
    |θ|^2 * ArcFejer.L m θ ≤ 1/(m:ℝ) := calc
  _ = |θ|^2 * ArcFejer.L m φ := by rw [he]
  _ ≤ (2*|φ|)^2 * ArcFejer.L m φ :=
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) h 2) (ArcFejer.nonneg m φ)
  _ = 4*|φ|^2 * ArcFejer.L m φ := by ring
  _ ≤ _ := ArcFejer.weighted m hφ

theorem weighted (m : ℕ) {θ : ℝ} (hθ : |θ| ≤ 2/3) :
    |θ|^2 * ArcFejer.L m θ ≤ 1/(m:ℝ) := by
  by_cases hhalf : |θ| ≤ 1/2
  · have hself : |θ| ≤ 2*|θ| := by linarith only [abs_nonneg θ]
    exact shifted_bound m hself hhalf rfl
  have hbig : 1/2 < |θ| := lt_of_not_ge hhalf
  by_cases hsign : 0 ≤ θ
  · rw [abs_of_nonneg hsign] at hbig hθ
    have hφ : |θ-1| = 1-θ := by
      rw [abs_of_nonpos (by linarith only [hθ])]
      ring
    refine shifted_bound m (φ := θ-1) ?_ ?_ (sub_one m θ).symm
    · rw [abs_of_nonneg hsign, hφ]
      linarith only [hθ]
    · rw [hφ]
      linarith only [hbig]
  · have hn := le_of_not_ge hsign
    rw [abs_of_nonpos hn] at hbig hθ
    have hφ : |θ+1| = θ+1 := abs_of_nonneg (by linarith only [hθ])
    refine shifted_bound m (φ := θ+1) ?_ ?_ (add_one m θ).symm
    · rw [abs_of_nonpos hn, hφ]
      linarith only [hθ]
    · rw [hφ]
      linarith only [hbig]

end BPSW.ArcPeriod

#check @BPSW.ArcPeriod.add_one
#check @BPSW.ArcPeriod.sub_one
#check @BPSW.ArcPeriod.weighted
#print axioms BPSW.ArcPeriod.add_one
#print axioms BPSW.ArcPeriod.sub_one
#print axioms BPSW.ArcPeriod.weighted
