import BPSW.ArcError

set_option Elab.async false
set_option maxHeartbeats 850000

namespace BPSW.ArcParameters

theorem scale_le {b : ℕ} (hb : 32 ≤ b) : 4*(100*(b+1)) ≤ 2^b := by
  induction b, hb using Nat.le_induction with
  | base => norm_num
  | succ b hb ih =>
    rw [pow_succ]
    omega

private theorem log_bound {b X Z : ℕ} (hb : 1 ≤ b) (hX : X = 2^b)
    (hZ : 0 < Z) (hle : Z ≤ X^3) : 1 + Real.log Z ≤ 4*(b:ℝ) := by
  have hpos : (0:ℝ) < Z := by exact_mod_cast hZ
  have hle' : (Z:ℝ) ≤ (X:ℝ)^3 := by exact_mod_cast hle
  have h := Real.log_le_log hpos hle'
  have hex : (X:ℝ) = (2:ℝ)^b := by exact_mod_cast hX
  rw [hex, Real.log_pow, Real.log_pow] at h
  have hlog2 : Real.log 2 ≤ 1 := by
    have ht := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)
    norm_num at ht
    exact ht
  have hc : (1:ℝ) ≤ b := by exact_mod_cast hb
  have hm := mul_le_mul_of_nonneg_left hlog2 (show (0:ℝ) ≤ b by positivity)
  norm_num at h
  linarith only [h, hc, hm]

theorem bound {b X P m M L Y : ℕ} (hb : 32 ≤ b) (hX : X = 2^b)
    (hbig : 8*b^288 ≤ X) (hP : P = 100*(b+1)) (hm : m = P*X*b^288) (hM : M = 4*m)
    (hL : 1 ≤ L) (hLX : L ≤ X) (hY : 1 ≤ Y) (hYX : Y ≤ X) :
    1 + Real.log M ≤ 5*(b:ℝ) ∧
    1 + Real.log (↑(16*Y*L:ℕ):ℝ) ≤ 4*(b:ℝ) ∧
    (L:ℝ) * ArcError.mu P M ≤ 16/(b:ℝ)^287 := by
  have hb₀ : 0 < b := by omega
  have hX₀ : 0 < X := by rw [hX]; positivity
  have hP₀ : 0 < P := by rw [hP]; positivity
  have hM₀ : 0 < M := by rw [hM, hm]; positivity
  have h4P : 4*P ≤ X := by rw [hP, hX]; exact scale_le hb
  have hbpow : b^288 ≤ X := by omega
  have hMle : M ≤ X^3 := calc
    M = (4*P)*X*b^288 := by rw [hM, hm]; ring
    _ ≤ X*X*X := Nat.mul_le_mul (Nat.mul_le_mul h4P le_rfl) hbpow
    _ = _ := by ring
  have h16 : 16 ≤ X := by
    rw [hX]
    exact Nat.pow_le_pow_right (by decide : 0 < 2) (show 4 ≤ b by omega)
  have hLYle : 16*Y*L ≤ X^3 := calc
    _ ≤ X*X*X := Nat.mul_le_mul (Nat.mul_le_mul h16 hYX) hLX
    _ = _ := by ring
  have hb₁ : 1 ≤ b := by omega
  have hbR : (0:ℝ) < b := by exact_mod_cast hb₀
  have hXR : (0:ℝ) < X := by exact_mod_cast hX₀
  have hPR : (0:ℝ) < P := by exact_mod_cast hP₀
  have hMR : (1:ℝ) ≤ M := by exact_mod_cast (show 1 ≤ M by omega)
  have hlog : 1 + Real.log M ≤ 5*(b:ℝ) := by
    have := log_bound hb₁ hX hM₀ hMle
    linarith only [this, hbR]
  refine ⟨hlog, log_bound hb₁ hX (by positivity) hLYle, ?_⟩
  have hLdiv : (L:ℝ)/X ≤ 1 := (div_le_one hXR).mpr (by exact_mod_cast hLX)
  have hmR : (M:ℝ) = 4*(P:ℝ)*(X:ℝ)*(b:ℝ)^288 := by
    rw [hM, hm]
    push_cast
    ring
  have hden : 5*(P:ℝ)/M = (5/4)/((X:ℝ)*(b:ℝ)^288) := by
    rw [hmR]
    field_simp [hXR.ne', hPR.ne', hbR.ne']
  have hlog₀ : 0 ≤ 1 + Real.log M := by
    have := Real.log_nonneg hMR
    linarith
  calc
    (L:ℝ) * ArcError.mu P M =
        ((5/2)*((L:ℝ)/X) * (1 + Real.log M)) / (b:ℝ)^288 := by
      rw [ArcError.mu, hden]
      field_simp [hXR.ne', hbR.ne']
      ring
    _ ≤ ((5/2)*(1:ℝ) * (5*(b:ℝ))) / (b:ℝ)^288 := by
      refine div_le_div_of_nonneg_right (mul_le_mul ?_ hlog hlog₀ (by norm_num)) (by positivity)
      exact mul_le_mul_of_nonneg_left hLdiv (by norm_num)
    _ = (25/2) / (b:ℝ)^287 := by
      rw [show (b:ℝ)^288 = (b:ℝ)^287*(b:ℝ) from pow_succ _ _]
      field_simp [hbR.ne']
      ring
    _ ≤ 16 / (b:ℝ)^287 := div_le_div_of_nonneg_right (by norm_num) (by positivity)

end BPSW.ArcParameters

#check @BPSW.ArcParameters.scale_le
#check @BPSW.ArcParameters.bound
#print axioms BPSW.ArcParameters.scale_le
#print axioms BPSW.ArcParameters.bound