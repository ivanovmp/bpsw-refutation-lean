import BPSW.ArcNode
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

set_option Elab.async false
set_option maxHeartbeats 650000

namespace BPSW.ArcLipschitz

private theorem phase_eq (a : ℝ) :
    ArcNode.e a = Complex.exp (Complex.I * (↑(2*Real.pi*a : ℝ) : ℂ)) := by
  unfold ArcNode.e
  congr 1
  push_cast
  ring

theorem phase (a b : ℝ) : ‖ArcNode.e a - ArcNode.e b‖ ≤ 8*|a-b| := by
  have he : ArcNode.e a = ArcNode.e b * ArcNode.e (a-b) := by
    unfold ArcNode.e
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hb : ‖ArcNode.e b‖ = 1 := by rw [phase_eq, Complex.norm_exp_I_mul_ofReal]
  calc
    _ = ‖ArcNode.e (a-b) - 1‖ := by
      rw [he, show ArcNode.e b * ArcNode.e (a-b) - ArcNode.e b =
        ArcNode.e b * (ArcNode.e (a-b) - 1) by ring, norm_mul, hb, one_mul]
    _ ≤ |2*Real.pi*(a-b)| := by
      rw [phase_eq, ← Real.norm_eq_abs]
      exact Real.norm_exp_I_mul_ofReal_sub_one_le
    _ = (2*Real.pi)*|a-b| := by rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2*Real.pi)]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [Real.pi_lt_four]) (abs_nonneg _)

private theorem exp_four : Real.exp 4 ≤ 64 := calc
  _ = (Real.exp 1)^4 := by simpa only [Nat.cast_ofNat, mul_one] using Real.exp_nat_mul 1 4
  _ ≤ (11/4:ℝ)^4 := pow_le_pow_left₀ (Real.exp_pos _).le
    (Real.exp_one_lt_d9.le.trans (by norm_num)) _
  _ ≤ _ := by norm_num

private theorem upper_ordered {a b : ℝ} (hab : a ≤ b) (hb : b ≤ 4) :
    Real.exp b - Real.exp a ≤ 64*(b-a) := by
  have he : Real.exp b * Real.exp (a-b) = Real.exp a := by
    rw [← Real.exp_add, show b+(a-b) = a by ring]
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (a-b)) (Real.exp_pos b).le
  rw [he] at h
  have hB := (Real.exp_le_exp.mpr hb).trans exp_four
  have hdiff : Real.exp b - Real.exp a ≤ Real.exp b * (b-a) := by nlinarith only [h]
  exact hdiff.trans (mul_le_mul_of_nonneg_right hB (sub_nonneg.mpr hab))

theorem exp_upper {a b : ℝ} (ha : a ≤ 4) (hb : b ≤ 4) :
    |Real.exp a - Real.exp b| ≤ 64*|a-b| := by
  rcases le_total a b with hab | hba
  · rw [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_exp.mpr hab)), abs_of_nonpos (sub_nonpos.mpr hab)]
    linarith only [upper_ordered hab hb]
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hba)), abs_of_nonneg (sub_nonneg.mpr hba)]
    exact upper_ordered hba ha

private theorem lower_ordered {a b : ℝ} (hab : a ≤ b) (ha : -1 ≤ a) :
    b-a ≤ 3*(Real.exp b - Real.exp a) := by
  have he : Real.exp a * Real.exp (b-a) = Real.exp b := by
    rw [← Real.exp_add, show a+(b-a) = b by ring]
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (b-a)) (Real.exp_pos a).le
  rw [he] at h
  have hdiff : Real.exp a * (b-a) ≤ Real.exp b - Real.exp a := by nlinarith only [h]
  have hmin : (1/3:ℝ) ≤ Real.exp (-1) := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (Real.exp_pos _) Real.exp_one_lt_three.le
  have hA := hmin.trans (Real.exp_le_exp.mpr ha)
  have he' := (mul_le_mul_of_nonneg_right hA (sub_nonneg.mpr hab)).trans hdiff
  linarith only [he']

theorem exp_lower {a b : ℝ} (ha : -1 ≤ a) (hb : -1 ≤ b) :
    |a-b| ≤ 3*|Real.exp a - Real.exp b| := by
  rcases le_total a b with hab | hba
  · rw [abs_of_nonpos (sub_nonpos.mpr hab), abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_exp.mpr hab))]
    linarith only [lower_ordered hab ha]
  · rw [abs_of_nonneg (sub_nonneg.mpr hba), abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hba))]
    exact lower_ordered hba hb

end BPSW.ArcLipschitz

#check @BPSW.ArcLipschitz.phase
#check @BPSW.ArcLipschitz.exp_upper
#check @BPSW.ArcLipschitz.exp_lower
#print axioms BPSW.ArcLipschitz.phase
#print axioms BPSW.ArcLipschitz.exp_upper
#print axioms BPSW.ArcLipschitz.exp_lower
