import BPSW.MarkEuler

set_option Elab.async false
set_option maxHeartbeats 650000

namespace BPSW.MarkRatio

theorem log_two_limits : (1 / 2 : ℝ) ≤ Real.log 2 ∧ Real.log 2 ≤ 1 := by
  have h₁ := Real.log_le_sub_one_of_pos (show 0 < (2 : ℝ)⁻¹ by positivity)
  have h₂ := Real.log_le_sub_one_of_pos (show 0 < (2 : ℝ) by norm_num)
  rw [Real.log_inv] at h₁
  norm_num at h₁ h₂ ⊢
  exact ⟨by linarith only [h₁], h₂⟩

theorem bounds {l u g : ℕ} (hl : 2 ≤ l) (hu : u = 2^g * l) :
    1 / (200 * (2 : ℝ)^g) ≤ MassClass.V (2^u) / MassClass.V (2^l) ∧
      MassClass.V (2^u) / MassClass.V (2^l) ≤ 200 / (2 : ℝ)^g := by
  have hlu : l ≤ u := by
    rw [hu]
    exact Nat.le_mul_of_pos_left _ (by positivity)
  have hx : 2 ≤ (2:ℕ)^l := by
    calc
      2 = (2:ℕ)^1 := by norm_num
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  have hxy : (2:ℕ)^l ≤ 2^u := Nat.pow_le_pow_right (by decide) hlu
  let G := (2 : ℝ)^g
  let L := (l : ℝ) * Real.log 2
  have hG : 0 < G := by dsimp [G]; positivity
  have hl' : (2:ℝ) ≤ l := by exact_mod_cast hl
  have hL : 1 ≤ L := calc
    1 = (2:ℝ) * (1/2) := by norm_num
    _ ≤ L := mul_le_mul hl' log_two_limits.1 (by norm_num) (by positivity)
  have hGL : 1 ≤ G*L := by
    have hG1 : 1 ≤ G := one_le_pow₀ (by norm_num)
    simpa only [one_mul] using mul_le_mul hG1 hL zero_le_one hG.le
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hlogl : Real.log (↑((2:ℕ)^l) : ℝ) = L := by
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  have hlogu : Real.log (↑((2:ℕ)^u) : ℝ) = G * L := by
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, hu]
    simp only [G, L, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_assoc]
  obtain ⟨hlo, hhi⟩ := MarkEuler.ratio_bounds hx hxy
  rw [hlogl, hlogu] at hlo hhi
  constructor
  · calc
      _ = L / (200 * (G*L)) := by
        field_simp [hG.ne', hL0.ne']
        ring
      _ ≤ L / (4 * (1 + 48 * (G*L))) := by
        apply div_le_div_of_nonneg_left hL0.le (by positivity)
        linarith only [hGL]
      _ ≤ _ := hlo
  · calc
      _ ≤ 4 * (1 + 48 * L) / (G*L) := hhi
      _ ≤ (200 * L) / (G*L) := div_le_div_of_nonneg_right
        (by linarith only [hL]) (mul_pos hG hL0).le
      _ = _ := by
        field_simp [hG.ne', hL0.ne']
        ring

end BPSW.MarkRatio

#check @BPSW.MarkRatio.log_two_limits
#check @BPSW.MarkRatio.bounds
#print axioms BPSW.MarkRatio.log_two_limits
#print axioms BPSW.MarkRatio.bounds
