import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

set_option Elab.async false
set_option maxHeartbeats 650000

namespace BPSW.PerronDistance

noncomputable def point (y : ℕ) : ℝ := (y:ℝ)+1/2

private theorem point_pos (y : ℕ) : 0 < point y := by unfold point; positivity

private theorem point_lt {n y : ℕ} (h : y < n) : point y < (n:ℝ) := by
  have hh : (↑(y+1:ℕ):ℝ) ≤ n := by exact_mod_cast (show y+1 ≤ n from h)
  rw [Nat.cast_add, Nat.cast_one] at hh
  unfold point
  linarith only [hh]

theorem log_pos_iff {n y : ℕ} (hn : 0 < n) :
    0 < Real.log (point y/(n:ℝ)) ↔ n ≤ y := by
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  rw [Real.log_pos_iff (div_pos (point_pos y) hnR).le, lt_div_iff₀ hnR, one_mul]
  constructor
  · intro h
    exact le_of_not_gt (fun h' => (point_lt h').not_gt h)
  · intro h
    have hh : (n:ℝ) ≤ y := by exact_mod_cast h
    unfold point
    linarith only [hh]

theorem log_ne_zero {n y : ℕ} (hn : 0 < n) : Real.log (point y/(n:ℝ)) ≠ 0 := by
  rcases le_or_gt n y with h | h
  · exact ((log_pos_iff hn).mpr h).ne'
  · have hnR : (0:ℝ) < n := by exact_mod_cast hn
    exact (Real.log_neg (div_pos (point_pos y) hnR) ((div_lt_one hnR).mpr (point_lt h))).ne

private theorem log_lower {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    1-a/b ≤ Real.log (b/a) := by
  have hh := Real.log_le_sub_one_of_pos (div_pos ha hb)
  rw [Real.log_div ha.ne' hb.ne'] at hh
  rw [Real.log_div hb.ne' ha.ne']
  linarith only [hh]

private theorem log_flip {y n : ℝ} (hy : 0 < y) (hn : 0 < n) :
    Real.log (n/y) = -Real.log (y/n) := by
  rw [Real.log_div hn.ne' hy.ne', Real.log_div hy.ne' hn.ne', neg_sub]

theorem near {y n : ℝ} (hy : 0 < y) (hn : 0 < n) (hhi : n ≤ 2*y) :
    |y-n|/(2*y) ≤ |Real.log (y/n)| := by
  rcases le_total n y with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    calc
      _ ≤ (y-n)/y := div_le_div_of_nonneg_left (sub_nonneg.mpr h) hy (by linarith only [hy])
      _ = 1-n/y := by rw [sub_div, div_self hy.ne']
      _ ≤ Real.log (y/n) := log_lower hn hy
      _ ≤ _ := le_abs_self _
  · rw [abs_of_nonpos (sub_nonpos.mpr h), neg_sub]
    calc
      _ ≤ (n-y)/n := div_le_div_of_nonneg_left (sub_nonneg.mpr h) hn hhi
      _ = 1-y/n := by rw [sub_div, div_self hn.ne']
      _ ≤ Real.log (n/y) := log_lower hy hn
      _ = -Real.log (y/n) := log_flip hy hn
      _ ≤ _ := neg_le_abs _

theorem far {y n : ℝ} (hy : 0 < y) (hn : 0 < n) (hfar : n < y/2 ∨ 2*y < n) :
    1/2 ≤ |Real.log (y/n)| := by
  rcases hfar with h | h
  · have hh : n/y ≤ 1/2 := (div_le_iff₀ hy).mpr (by linarith only [h])
    calc
      _ ≤ 1-n/y := by linarith only [hh]
      _ ≤ Real.log (y/n) := log_lower hn hy
      _ ≤ _ := le_abs_self _
  · have hh : y/n ≤ 1/2 := (div_le_iff₀ hn).mpr (by linarith only [h])
    calc
      _ ≤ 1-y/n := by linarith only [hh]
      _ ≤ Real.log (n/y) := log_lower hy hn
      _ = -Real.log (y/n) := log_flip hy hn
      _ ≤ _ := neg_le_abs _

end BPSW.PerronDistance

#check @BPSW.PerronDistance.log_pos_iff
#check @BPSW.PerronDistance.log_ne_zero
#check @BPSW.PerronDistance.near
#check @BPSW.PerronDistance.far
#print axioms BPSW.PerronDistance.log_pos_iff
#print axioms BPSW.PerronDistance.log_ne_zero
#print axioms BPSW.PerronDistance.near
#print axioms BPSW.PerronDistance.far