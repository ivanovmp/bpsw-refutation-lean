import BPSW.SignalLine
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith

set_option Elab.async false
set_option maxHeartbeats 850000

open scoped BigOperators

namespace BPSW.SignalSpacing

theorem angle {X n r : ℕ} {P : ℝ}
    (hn : n ∈ Finset.Icc 1 X) (hr : r ∈ Finset.Icc 1 X)
    (hP : 0 < P) (hPX : 2*Real.log X ≤ P) :
    |(Real.log n - Real.log r)/P| ≤ 1/2 := by
  obtain ⟨hn₁, hnX⟩ := Finset.mem_Icc.mp hn
  obtain ⟨hr₁, hrX⟩ := Finset.mem_Icc.mp hr
  have hn₁' : (1:ℝ) ≤ n := by exact_mod_cast hn₁
  have hr₁' : (1:ℝ) ≤ r := by exact_mod_cast hr₁
  have hn₀ := Real.log_nonneg hn₁'
  have hr₀ := Real.log_nonneg hr₁'
  have hnX' := Real.log_le_log (zero_lt_one.trans_le hn₁')
    (show (n:ℝ) ≤ X by exact_mod_cast hnX)
  have hrX' := Real.log_le_log (zero_lt_one.trans_le hr₁')
    (show (r:ℝ) ≤ X by exact_mod_cast hrX)
  rw [abs_div, abs_of_pos hP]
  apply (div_le_iff₀ hP).mpr
  exact abs_le.mpr ⟨by linarith only [hn₀, hrX', hPX], by linarith only [hr₀, hnX', hPX]⟩

private theorem log_order {a b X : ℝ} (ha : 0 < a) (hab : a ≤ b) (hbX : b ≤ X) :
    b-a ≤ X*(Real.log b-Real.log a) := by
  have hb := ha.trans_le hab
  have hlog := Real.log_le_sub_one_of_pos (div_pos ha hb)
  rw [Real.log_div ha.ne' hb.ne'] at hlog
  have hd : 1-a/b ≤ Real.log b - Real.log a := by linarith only [hlog]
  calc
    b-a = b*(1-a/b) := by
      rw [mul_sub, mul_one, ← mul_div_assoc, mul_comm b a, mul_div_cancel_right₀ _ hb.ne']
    _ ≤ b*(Real.log b-Real.log a) := mul_le_mul_of_nonneg_left hd hb.le
    _ ≤ _ := mul_le_mul_of_nonneg_right hbX (sub_nonneg.mpr (Real.log_le_log ha hab))

theorem spacing {X n r : ℕ} (hn : n ∈ Finset.Icc 1 X) (hr : r ∈ Finset.Icc 1 X) :
    |(n:ℝ)-(r:ℝ)| ≤ (X:ℝ)*|Real.log n - Real.log r| := by
  obtain ⟨hn₁, hnX⟩ := Finset.mem_Icc.mp hn
  obtain ⟨hr₁, hrX⟩ := Finset.mem_Icc.mp hr
  have hnp : (0:ℝ) < n := by exact_mod_cast (show 0 < n from hn₁)
  have hrp : (0:ℝ) < r := by exact_mod_cast (show 0 < r from hr₁)
  rcases le_total (n:ℝ) (r:ℝ) with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr h), abs_of_nonpos (sub_nonpos.mpr (Real.log_le_log hnp h)),
      neg_sub, neg_sub]
    exact log_order hnp h (by exact_mod_cast hrX)
  · rw [abs_of_nonneg (sub_nonneg.mpr h), abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hrp h))]
    exact log_order hrp h (by exact_mod_cast hnX)

theorem bound {X n r : ℕ} {P : ℝ}
    (hn : n ∈ Finset.Icc 1 X) (hr : r ∈ Finset.Icc 1 X) (hne : n ≠ r)
    (hP : 0 < P) (hPX : 2*Real.log X ≤ P) (m : ℕ) :
    ‖∑ k ∈ ArcGrid.freq m, ArcNode.e (((Real.log n - Real.log r)/P)*(k:ℝ))‖ ≤
      P*(X:ℝ)/(2*|(n:ℝ)-(r:ℝ)|) := by
  let d := Real.log (n:ℝ) - Real.log (r:ℝ)
  let F : ℝ := ‖∑ k ∈ ArcGrid.freq m, ArcNode.e ((d/P)*(k:ℝ))‖
  have hF : 0 ≤ F := norm_nonneg _
  have hw : 2*|d/P| * F ≤ 1 := SignalLine.weighted (angle hn hr hP hPX) m
  rw [abs_div, abs_of_pos hP] at hw
  have hW : 2*|d| * F ≤ P := by
    have hh : (2*|d| * F)/P ≤ 1 := calc
      _ = 2*(|d|/P)*F := by ring
      _ ≤ _ := hw
    simpa only [one_mul] using (div_le_iff₀ hP).mp hh
  have hnr : |(n:ℝ)-(r:ℝ)| > 0 := abs_pos.mpr (sub_ne_zero.mpr (by exact_mod_cast hne))
  change F ≤ P*(X:ℝ)/(2*|(n:ℝ)-(r:ℝ)|)
  apply (le_div_iff₀ (mul_pos (by norm_num) hnr)).mpr
  calc
    _ = (2*F)*|(n:ℝ)-(r:ℝ)| := by ring
    _ ≤ (2*F)*((X:ℝ)*|d|) := mul_le_mul_of_nonneg_left (spacing hn hr) (by positivity)
    _ = (2*|d| * F)*(X:ℝ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hW (Nat.cast_nonneg _)

end BPSW.SignalSpacing

#check @BPSW.SignalSpacing.angle
#check @BPSW.SignalSpacing.spacing
#check @BPSW.SignalSpacing.bound
#print axioms BPSW.SignalSpacing.angle
#print axioms BPSW.SignalSpacing.spacing
#print axioms BPSW.SignalSpacing.bound