import BPSW.NeutralSubsetEnergy

set_option Elab.async false
set_option maxHeartbeats 1500000

open scoped BigOperators Classical

namespace BPSW.NeutralSubsetMoment

open NeutralSubsetEnergy (characterEnergy not_correct_bools_of_starter_energy)

private theorem norm_pow_sub_one_le (z : ℂ) (hz : ‖z‖ ≤ 1) (j : ℕ) :
    ‖z ^ j - 1‖ ≤ (j : ℝ) * ‖z - 1‖ := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show z ^ j.succ - 1 = (z ^ j - 1) * z + (z - 1) by rw [pow_succ]; ring]
    calc
      _ ≤ ‖(z ^ j - 1) * z‖ + ‖z - 1‖ := norm_add_le _ _
      _ ≤ ‖z ^ j - 1‖ + ‖z - 1‖ := by
        rw [norm_mul]
        exact add_le_add_left
          (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hz (norm_nonneg (z ^ j - 1))) _
      _ ≤ (j : ℝ) * ‖z - 1‖ + ‖z - 1‖ := add_le_add_left ih _
      _ = (j.succ : ℝ) * ‖z - 1‖ := by rw [Nat.cast_succ]; ring

private theorem norm_sub_one_sq (z : ℂ) (hz : ‖z‖ = 1) :
    ‖z - 1‖ ^ 2 = 2 * (1 - z.re) := by
  have hzSq : Complex.normSq z = 1 := by rw [← Complex.sq_norm, hz, one_pow]
  rw [Complex.normSq_apply] at hzSq
  rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.one_re, Complex.one_im, sub_zero]
  nlinarith only [hzSq]

private theorem re_pow_lower (z : ℂ) (hz : ‖z‖ = 1) (j : ℕ) :
    1 - (j : ℝ) ^ 2 * (1 - z.re) ≤ (z ^ j).re := by
  have h := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr (norm_pow_sub_one_le z hz.le j)
  rw [mul_pow, norm_sub_one_sq (z ^ j) (by rw [norm_pow, hz, one_pow]), norm_sub_one_sq z hz] at h
  nlinarith only [h]

/-- At a point of the unit circle, a geometric sum has a squared norm
bounded below in terms of the real-part deficit of that point. -/
theorem geom_moment_lower (z : ℂ) (hz : ‖z‖ = 1) (K : ℕ) :
    (K : ℝ) ^ 2 - 2 * (K : ℝ) ^ 4 * (1 - z.re) ≤
      ‖∑ j ∈ Finset.range K, z ^ j‖ ^ 2 := by
  have hDeficit : 0 ≤ 1 - z.re := by
    linarith only [norm_sub_one_sq z hz, sq_nonneg ‖z - 1‖]
  have hTerm (j : ℕ) (hj : j ∈ Finset.range K) :
      1 - (K : ℝ) ^ 2 * (1 - z.re) ≤ (z ^ j).re := by
    have hjR : (j : ℝ) ≤ (K : ℝ) := by exact_mod_cast (Finset.mem_range.mp hj).le
    have hjSq := pow_le_pow_left₀ (show 0 ≤ (j : ℝ) by positivity) hjR 2
    have hMul := mul_le_mul_of_nonneg_right hjSq hDeficit
    linarith only [hMul, re_pow_lower z hz j]
  let w : ℂ := ∑ j ∈ Finset.range K, z ^ j
  have hRe : (K : ℝ) * (1 - (K : ℝ) ^ 2 * (1 - z.re)) ≤ w.re := calc
    _ = ∑ _j ∈ Finset.range K, (1 - (K : ℝ) ^ 2 * (1 - z.re)) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ ∑ j ∈ Finset.range K, (z ^ j).re := Finset.sum_le_sum hTerm
    _ = w.re := (map_sum Complex.reAddGroupHom (fun j => z ^ j) (Finset.range K)).symm
  have hMul := mul_le_mul_of_nonneg_left hRe (show 0 ≤ 2 * (K : ℝ) by positivity)
  have hSquare : 2 * (K : ℝ) * w.re - (K : ℝ) ^ 2 ≤ ‖w‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    nlinarith only [sq_nonneg (w.re - (K : ℝ)), sq_nonneg w.im]
  have hLower : (K : ℝ) ^ 2 - 2 * (K : ℝ) ^ 4 * (1 - z.re) ≤
      2 * (K : ℝ) * w.re - (K : ℝ) ^ 2 := by nlinarith only [hMul]
  exact hLower.trans hSquare

variable {ι G : Type*} [CommGroup G] [Fintype G]

/-- A moment bound on a finite superset forces the corresponding energy bound
on the selected indices, where the labels agree with the character. -/
theorem character_energy_ge_of_moment (S T : Finset ι) (g : ι → G)
    (χ : AddChar (Additive G) ℂ) (z : ι → ℂ) (K : ℕ) (L : ℝ)
    (hST : S ⊆ T) (hZ : ∀ i ∈ S, z i = χ (Additive.ofMul (g i))) (hK : 0 < K)
    (hMoment : (∑ i ∈ T, ‖∑ j ∈ Finset.range K, z i ^ j‖ ^ 2) ≤
      (K : ℝ) ^ 2 * (S.card : ℝ) - 2 * (K : ℝ) ^ 4 * L) :
    L ≤ characterEnergy S g χ := by
  have hLocal (i : ι) (hi : i ∈ S) :
      (K : ℝ) ^ 2 - 2 * (K : ℝ) ^ 4 * (1 - (χ (Additive.ofMul (g i))).re) ≤
        ‖∑ j ∈ Finset.range K, z i ^ j‖ ^ 2 := by
    rw [hZ i hi]
    exact geom_moment_lower _ (χ.norm_apply _) K
  have hSum := Finset.sum_le_sum hLocal
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum,
    mul_comm (S.card : ℝ) ((K : ℝ) ^ 2)] at hSum
  change (K : ℝ) ^ 2 * (S.card : ℝ) - 2 * (K : ℝ) ^ 4 * characterEnergy S g χ ≤ _ at hSum
  have hRestrict : (∑ i ∈ S, ‖∑ j ∈ Finset.range K, z i ^ j‖ ^ 2) ≤
      ∑ i ∈ T, ‖∑ j ∈ Finset.range K, z i ^ j‖ ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg hST (fun _ _ _ => sq_nonneg _)
  have hBoth := hSum.trans (hRestrict.trans hMoment)
  have hCoeff : 0 < 2 * (K : ℝ) ^ 4 := by positivity
  by_contra! hBad
  have hScaled := mul_lt_mul_of_pos_left hBad hCoeff
  linarith only [hBoth, hScaled]

/-- Under the starter conditions, each nontrivial character can supply either
its energy bound directly or a moment bound that implies it. -/
theorem not_correct_bools_of_starter_moments {a : ℕ} {S : Finset ℕ}
    (ha : Nat.Prime a) (ha40 : a % 40 = 3) (haS : a ∉ S)
    (hPrime : ∀ p ∈ S, p.Prime ∧ p % 40 = 3 ∧ p - 1 ∣ a - 1 ∧ p + 1 ∣ a + 1)
    (g : ℕ → G) (φ : G →* (ZMod ((a ^ 2 - 1) / 2))ˣ)
    (hLabels : ∀ p ∈ S, (↑(φ (g p)) : ZMod ((a ^ 2 - 1) / 2)) = (p : ZMod ((a ^ 2 - 1) / 2)))
    (hDichotomy : ∀ χ : AddChar (Additive G) ℂ, χ ≠ 1 →
      4 * Real.log (2 * (Fintype.card G : ℝ)) ≤ characterEnergy S g χ ∨
        ∃ (T : Finset ℕ) (z : ℕ → ℂ) (K : ℕ),
          S ⊆ T ∧ (∀ i ∈ S, z i = χ (Additive.ofMul (g i))) ∧ 0 < K ∧
            (∑ i ∈ T, ‖∑ j ∈ Finset.range K, z i ^ j‖ ^ 2) ≤
              (K : ℝ) ^ 2 * (S.card : ℝ) -
                2 * (K : ℝ) ^ 4 * (4 * Real.log (2 * (Fintype.card G : ℝ))))
    (hSize : 2 * (Fintype.card G : ℝ) < (2 : ℝ) ^ S.card) :
    (¬ ∀ n, bpswWW n = true ↔ n.Prime) ∧
      (¬ ∀ n, bpswSW n = true ↔ n.Prime) ∧
      (¬ ∀ n, bpswWS n = true ↔ n.Prime) ∧
      (¬ ∀ n, bpswSS n = true ↔ n.Prime) := by
  apply not_correct_bools_of_starter_energy ha ha40 haS hPrime g φ hLabels _ hSize
  intro χ hχ
  rcases hDichotomy χ hχ with hEnergy | ⟨T, z, K, hST, hZ, hK, hMoment⟩
  · exact hEnergy
  · exact character_energy_ge_of_moment S T g χ z K _ hST hZ hK hMoment

end BPSW.NeutralSubsetMoment

#check @BPSW.NeutralSubsetMoment.geom_moment_lower
#check @BPSW.NeutralSubsetMoment.character_energy_ge_of_moment
#check @BPSW.NeutralSubsetMoment.not_correct_bools_of_starter_moments
#print axioms BPSW.NeutralSubsetMoment.geom_moment_lower
#print axioms BPSW.NeutralSubsetMoment.character_energy_ge_of_moment
#print axioms BPSW.NeutralSubsetMoment.not_correct_bools_of_starter_moments
