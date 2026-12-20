import BPSW.PerronDistance
import Mathlib.Tactic.Ring

set_option Elab.async false
set_option maxHeartbeats 850000

namespace BPSW.PerronHeight

open PerronDistance (point)

private theorem point_bounds {H y : ℕ} (hH : 0 < H) (hlo : H ≤ y) (hhi : y ≤ 2*H) :
    (H:ℝ) ≤ point y ∧ point y ≤ 3*(H:ℝ) := by
  have h₁ : (1:ℝ) ≤ H := by exact_mod_cast (show 1 ≤ H from hH)
  have hloR : (H:ℝ) ≤ y := by exact_mod_cast hlo
  have hhiR : (y:ℝ) ≤ 2*(H:ℝ) := by exact_mod_cast hhi
  unfold point
  exact ⟨by linarith only [hloR], by linarith only [hhiR, h₁]⟩

theorem bounds {b H y : ℕ} (hb : 2 ≤ b) (hH : 0 < H) (hX : 2*H ≤ 2^b)
    (hlo : H ≤ y) (hhi : y ≤ 2*H) :
    1 ≤ point y ∧ point y ≤ 3*(H:ℝ) ∧
      Real.exp ((1+1/(b:ℝ))*Real.log (point y)) ≤ 32*(H:ℝ) ∧
      4*(1+Real.log (2*(6*H)+2*y+2:ℕ)) ≤ 32*(b:ℝ) := by
  obtain ⟨hptlo, hpthi⟩ := point_bounds hH hlo hhi
  have hH₁ : (1:ℝ) ≤ H := by exact_mod_cast (show 1 ≤ H from hH)
  have hpt₁ : 1 ≤ point y := hH₁.trans hptlo
  have hpt₀ := zero_lt_one.trans_le hpt₁
  have hb₂ : (2:ℝ) ≤ b := by exact_mod_cast hb
  have hb₀ : (0:ℝ) < b := by linarith only [hb₂]
  have hX' : 2*(H:ℝ) ≤ (2:ℝ)^b := by exact_mod_cast hX
  have hptPow : point y ≤ (2:ℝ)^(b+1) := calc
    _ ≤ 3*(H:ℝ) := hpthi
    _ ≤ 2*(2*(H:ℝ)) := by linarith only [hH₁]
    _ ≤ 2*(2:ℝ)^b := mul_le_mul_of_nonneg_left hX' (by norm_num)
    _ = _ := (pow_succ' _ _).symm
  have hlog2 : 0 ≤ Real.log 2 := (Real.log_pos (by norm_num)).le
  have hlog : Real.log (point y) / (b:ℝ) ≤ 2*Real.log 2 := by
    apply (div_le_iff₀ hb₀).mpr
    calc
      _ ≤ Real.log ((2:ℝ)^(b+1)) := Real.log_le_log hpt₀ hptPow
      _ = ((b:ℝ)+1)*Real.log 2 := by rw [Real.log_pow, Nat.cast_add, Nat.cast_one]
      _ ≤ (2*(b:ℝ))*Real.log 2 :=
        mul_le_mul_of_nonneg_right (by linarith only [hb₂]) hlog2
      _ = _ := by ring
  have hex : Real.exp (2*Real.log 2) = 4 := by
    have hh := Real.exp_nat_mul (Real.log 2) 2
    rw [Real.exp_log (by norm_num : (0:ℝ) < 2)] at hh
    norm_num at hh
    exact hh
  refine ⟨hpt₁, hpthi, ?_, ?_⟩
  · calc
      _ = point y * Real.exp (Real.log (point y)/(b:ℝ)) := by
        rw [show (1+1/(b:ℝ))*Real.log (point y) =
          Real.log (point y)+Real.log (point y)/(b:ℝ) by ring, Real.exp_add, Real.exp_log hpt₀]
      _ ≤ (3*(H:ℝ))*4 :=
        mul_le_mul hpthi ((Real.exp_le_exp.mpr hlog).trans_eq hex) (Real.exp_pos _).le (by positivity)
      _ ≤ _ := by linarith only [hH₁]
  · let N := 2*(6*H)+2*y+2
    have hN₀ : 0 < N := by dsimp [N]; omega
    have hN : N ≤ (2:ℕ)^(b+4) := calc
      _ ≤ 16*(2*H) := by dsimp [N]; omega
      _ ≤ 16*2^b := Nat.mul_le_mul_left 16 hX
      _ = _ := by rw [pow_add, show (2:ℕ)^4 = 16 by decide, mul_comm]
    have hlog2' := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)
    norm_num at hlog2'
    have hlogN : Real.log N ≤ (b:ℝ)+4 := calc
      _ ≤ Real.log ((2:ℝ)^(b+4)) := Real.log_le_log (by exact_mod_cast hN₀) (by exact_mod_cast hN)
      _ = ((b:ℝ)+4)*Real.log 2 := by
        rw [Real.log_pow, Nat.cast_add, Nat.cast_ofNat]
      _ ≤ _ := mul_le_of_le_one_right (by positivity) hlog2'
    change 4*(1+Real.log N) ≤ _
    linarith only [hlogN, hb₂]

theorem left {b H y : ℕ} (hb : 0 < b) (hH : 0 < H) (hlo : H ≤ y) (hhi : y ≤ 2*H)
    {δ : ℝ} (hδ : 0 ≤ δ) (hdec : 1000*Real.log b ≤ δ*Real.log H) :
    Real.exp ((1-δ)*Real.log (point y)) ≤ 3*(H:ℝ)/(b:ℝ)^1000 := by
  obtain ⟨hptlo, hpthi⟩ := point_bounds hH hlo hhi
  have hHR : (0:ℝ) < H := by exact_mod_cast hH
  have hbR : (0:ℝ) < b := by exact_mod_cast hb
  have hpt₀ := hHR.trans_le hptlo
  have hdec' : 1000*Real.log b ≤ δ*Real.log (point y) :=
    hdec.trans (mul_le_mul_of_nonneg_left (Real.log_le_log hHR hptlo) hδ)
  have hex : Real.exp (-(δ*Real.log (point y))) ≤ 1/(b:ℝ)^1000 := calc
    _ ≤ Real.exp (-(1000*Real.log b)) := Real.exp_le_exp.mpr (neg_le_neg hdec')
    _ = _ := by
      rw [Real.exp_neg, show (1000:ℝ) = ↑(1000:ℕ) by norm_num, Real.exp_nat_mul, Real.exp_log hbR, one_div]
  calc
    _ = point y * Real.exp (-(δ*Real.log (point y))) := by
      rw [show (1-δ)*Real.log (point y) = Real.log (point y) + -(δ*Real.log (point y)) by ring,
        Real.exp_add, Real.exp_log hpt₀]
    _ ≤ (3*(H:ℝ))*(1/(b:ℝ)^1000) :=
      mul_le_mul hpthi hex (Real.exp_pos _).le (by positivity)
    _ = _ := mul_one_div _ _

end BPSW.PerronHeight

#check @BPSW.PerronHeight.bounds
#check @BPSW.PerronHeight.left
#print axioms BPSW.PerronHeight.bounds
#print axioms BPSW.PerronHeight.left