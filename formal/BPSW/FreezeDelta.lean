import BPSW.ShiftTriangle
import BPSW.TerminalHarmonic

set_option Elab.async false
set_option maxHeartbeats 650000

open scoped BigOperators Classical
open BPSW.MassConvolution

namespace BPSW.FreezeDelta

private theorem term (w u : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    |ShiftTriangle.delta w c u| ≤ P w u + c := by
  have hp : 0 ≤ P w u := by
    unfold P
    split
    · next hu => exact Real.log_nonneg (by exact_mod_cast hu.1.one_le)
    · exact le_rfl
  have hU : 0 ≤ U w u c ∧ U w u c ≤ c := by
    unfold U
    split
    · exact ⟨hc, le_rfl⟩
    · exact ⟨le_rfl, hc⟩
  change |P w u - U w u c| ≤ _
  rw [sub_eq_add_neg]
  calc
    _ ≤ |P w u| + |-U w u c| := abs_add_le _ _
    _ = P w u + U w u c := by rw [abs_of_nonneg hp, abs_neg, abs_of_nonneg hU.1]
    _ ≤ _ := add_le_add le_rfl hU.2

theorem bound (w Y : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    (∑ u ∈ Finset.Icc 1 Y, |ShiftTriangle.delta w c u|) ≤ (6+c)*(Y:ℝ) := by
  calc
    _ ≤ ∑ u ∈ Finset.Icc 1 Y, (P w u + c) := Finset.sum_le_sum fun u _ => term w u hc
    _ = (∑ u ∈ Finset.Icc 1 Y, P w u) + (Y:ℝ)*c := by
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
    _ ≤ 6*(Y:ℝ) + (Y:ℝ)*c := add_le_add (TerminalHarmonic.raw w Y) le_rfl
    _ = _ := by ring

end BPSW.FreezeDelta

#check @BPSW.FreezeDelta.bound
#print axioms BPSW.FreezeDelta.bound
