import BPSW.ArcTask
import BPSW.SignalPhase
import BPSW.SieveDyadic
import BPSW.TwistSeries
import BPSW.TwistTarget
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000

open Filter

namespace BPSW.PerronTime

noncomputable def time (b : ℕ) (k : ℤ) : ℝ :=
  2 * Real.pi * (k : ℝ) / (ArcTask.period b : ℝ)

theorem eventual : ∀ᶠ b : ℕ in atTop, ∀ k ∈ ArcGrid.freq (ArcTask.degree b),
    (b : ℝ)^300 + |time b k| ≤ TwistTarget.height b := by
  filter_upwards [SieveDyadic.dominates 8 288, SieveDyadic.dominates 1 300] with b hb hT
  intro k hk
  let X : ℝ := (2 : ℝ)^b
  have hX : 1 ≤ X := one_le_pow₀ (by norm_num)
  have hX₀ : 0 ≤ X := zero_le_one.trans hX
  have hP : (0 : ℝ) < ArcTask.period b := by
    unfold ArcTask.period
    positivity
  have hπ : 2 * Real.pi ≤ 8 := by linarith only [Real.pi_le_four]
  have hkZ : |k| ≤ (ArcTask.degree b : ℤ) := abs_le.mpr (Finset.mem_Icc.mp hk)
  have hkR : |(k : ℝ)| ≤ (ArcTask.degree b : ℝ) := by
    rw [← Int.cast_abs]
    exact_mod_cast hkZ
  have htime : |time b k| ≤ X^2 := calc
    _ = (2 * Real.pi) * |(k : ℝ)| / (ArcTask.period b : ℝ) := by
      rw [time, abs_div, abs_of_pos hP, abs_mul,
        abs_of_pos (mul_pos (by norm_num) Real.pi_pos)]
    _ ≤ 8 * (ArcTask.degree b : ℝ) / (ArcTask.period b : ℝ) :=
      div_le_div_of_nonneg_right (mul_le_mul hπ hkR (abs_nonneg _) (by norm_num)) hP.le
    _ = X * (8 * (b : ℝ)^288) := by
      apply (div_eq_iff hP.ne').2
      unfold ArcTask.degree X
      push_cast
      ring
    _ ≤ X^2 := by
      rw [pow_two]
      exact mul_le_mul_of_nonneg_left hb hX₀
  have hT' : (b : ℝ)^300 ≤ X := by simpa only [one_mul] using hT
  have hTx : (b : ℝ)^300 ≤ X^2 :=
    hT'.trans (by rw [pow_two]; exact le_mul_of_one_le_right hX₀ hX)
  change (b : ℝ)^300 + |time b k| ≤ 2 * X^2
  exact (add_le_add hTx htime).trans_eq (by ring)

theorem rot {H n : ℕ} (hH : 0 < H) (hn : 0 < n) (b : ℕ) (k : ℤ) :
    SignalPhase.rot (ArcTask.period b) H k n =
      TwistSeries.spin (time b k) H * TwistSeries.spin (-(time b k)) n := by
  have hHR : (H : ℝ) ≠ 0 := by exact_mod_cast hH.ne'
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  unfold SignalPhase.rot ArcNode.e TwistSeries.spin time
  rw [← Complex.exp_add, Real.log_div hnR hHR]
  congr 1
  push_cast
  ring

end BPSW.PerronTime

#check @BPSW.PerronTime.eventual
#check @BPSW.PerronTime.rot
#print axioms BPSW.PerronTime.eventual
#print axioms BPSW.PerronTime.rot
