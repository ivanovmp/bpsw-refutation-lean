import BPSW.MarginDyad
import BPSW.FreezeDelta
import BPSW.SlotPrice

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical
open Filter BPSW.SlotRows BPSW.SlotIndex BPSW.TerminalMean BPSW.TerminalClip

namespace BPSW.MarginInitial


open BPSW.ShiftTriangle BPSW.SlotPrice

variable {a w : ℕ}

theorem small (w k : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    ∑ i ∈ Finset.Icc 1 (2^k), |delta w c i| / i ≤ 2*(6+c)*((k:ℝ)+1) := by
  let f (i : ℕ) := |delta w c i|
  have h := MarginDyad.interval (f := f) (C := 6+c)
    (fun i => abs_nonneg _) (Nat.zero_le k) (fun y _ => FreezeDelta.bound w y hc)
  rw [pow_zero,Nat.sub_zero] at h
  have he := FreezeDelta.bound w 1 hc
  simp only [Finset.Icc_self,Finset.sum_singleton,Nat.cast_one,mul_one] at he
  rw [Finset.Icc_eq_cons_Ioc (show 1 ≤ (2:ℕ)^k from Nat.one_le_pow _ _ (by decide)),Finset.sum_cons,Nat.cast_one,div_one]
  exact (add_le_add he h).trans (by linarith)

theorem bound (ha : 1 ≤ a) :
    ∑ i ∈ Finset.Icc 1 (2^(442*a)), |delta (2^a) (C (2^a)) i| / i ≤
      200000 * ((a:ℝ)+1)^2 := by
  have hw : 1 < (2:ℕ)^a := one_lt_pow₀ (by decide) (by omega)
  obtain ⟨hp,hu⟩ := SlotEuler.upper hw
  have hlog : Real.log (↑(2^a:ℕ):ℝ) ≤ a := by
    rw [Nat.cast_pow,Real.log_pow]
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < ↑(2:ℕ))
    norm_num at h ⊢
    exact mul_le_of_le_one_right (Nat.cast_nonneg _) h
  have he : 6 + C (2^a) ≤ 200 * ((a:ℝ)+1) := by
    unfold C
    linarith only [hu,hlog,Nat.cast_nonneg (α := ℝ) a]
  have hc : 0 ≤ C (2^a) := div_nonneg zero_le_one hp.le
  refine (small _ _ hc).trans ?_
  push_cast
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he
    (by norm_num : (0:ℝ) ≤ 2)) (by positivity)).trans ?_
  nlinarith only [Nat.cast_nonneg (α := ℝ) a,sq_nonneg (a:ℝ)]

end BPSW.MarginInitial

#check @BPSW.MarginInitial.small
#check @BPSW.MarginInitial.bound
#print axioms BPSW.MarginInitial.small
#print axioms BPSW.MarginInitial.bound
