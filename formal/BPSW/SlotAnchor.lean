import BPSW.SlotApprox

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical
open Filter BPSW.MassBox BPSW.MassRough BPSW.MassData BPSW.MassClass BPSW.SlotPrice BPSW.SlotSum

namespace BPSW.SlotAnchor


open BPSW.SlotApprox BPSW.SlotAverage BPSW.ShortTail
open BPSW.BoxDyadic (D left)
variable {s m w r : ℕ} {δ : ℝ}

theorem bound (hn : 2 ≤ N s m) (hw : 120120 ≤ w) (hl : w ≤ 2^left s m)
    (hr : Even r) (he : fee r ≤ δ) (hd : 0 < δ) (hu : δ ≤ 1/8)
    (hx : Real.log (↑(2*N s m:ℕ):ℝ) ≤ (1+δ)*Real.log (N s m))
    (ha : 23040 * (D s m:ℝ) * (w:ℝ)^(2*r+5) ≤ δ * (N s m * V w)) :
    |centerSum s m (single w (C w))| ≤ 7*δ*center s m := by
  let n := N s m
  have hc : 0 ≤ center s m := by
    unfold center BoxPrime.mass BoxWeight.mass
    exact div_nonneg (Finset.sum_nonneg fun _ _ => by positivity) (by norm_num)
  have he' : fee r < 1 := by linarith
  have hp := (SlotEuler.upper (show 1 < w by omega)).1
  have hn' : 0 < n := by unfold n; omega
  have hD : 1 ≤ (D s m:ℝ) := by
    exact_mod_cast (show 1 ≤ D s m by unfold D; exact Nat.pow_pos (by decide))
  have hb : (w:ℝ)^(2*r+5) ≤ δ * (N s m * V w) :=
    le_trans (le_mul_of_one_le_left (by positivity) (by linarith only [hD])) ha
  have hf : BoxPrime.mass s m * D s m * (w:ℝ)^(2*r+5) ≤
      δ * (N s m * V w * center s m) := by
    have hh := mul_le_mul_of_nonneg_right ha hc
    unfold center at *
    linarith only [hh]
  rw [subtract]
  refine difference (mul_pos (Nat.cast_pos.mpr hn') hp) hc ?_ ?_
  · obtain ⟨hl',hu'⟩ := MassSlots.bounds hw hl hr he' n
    obtain ⟨ha',hb'⟩ := weighted w hn hx hd.le (f := F s m) (by
      intro i; unfold F BoxWeight.weight; split <;> positivity)
    refine enclose (by positivity) hd hu he ?_ ?_ hf ha' hb'
    · unfold n at hl'
      linarith only [hl']
    · unfold n at hu'
      rw [← mul_div_assoc _ _ (1-fee r)] at hu'
      convert hu' using 1
      ring
  · obtain ⟨hl',hu'⟩ := MassClass.plain (by omega : 1 ≤ w) hr he' (N s m)
    obtain ⟨ha',hb'⟩ := weighted w hn hx hd.le (f := fun _ => 1) (fun _ => zero_le_one)
    rw [Finset.sum_const,nsmul_eq_mul,mul_one] at ha' hb'
    refine enclose (by positivity) hd hu he ?_ ?_ hb ha' hb'
    · linarith only [hl']
    · rw [← mul_div_assoc _ _ (1-fee r)] at hu'
      exact hu'

end BPSW.SlotAnchor

#check @BPSW.SlotAnchor.bound
#print axioms BPSW.SlotAnchor.bound
