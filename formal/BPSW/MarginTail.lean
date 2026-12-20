import BPSW.FreezeFixed

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical
open Filter BPSW.SlotRows BPSW.SlotIndex BPSW.TerminalMean BPSW.TerminalClip

namespace BPSW.MarginTail


open BPSW.MassConvolution BPSW.FreezeHarmonic

variable {x j n : ℕ} {h : ℝ}

theorem raw (w j : ℕ) (hx : 1 ≤ x) :
    (∑ v ∈ Finset.Icc 1 x, ∑ l ∈ rows v (j+1), (l.map (P w)).prod) ≤
      6 * x * (Real.log x + 6*j)^j := by
  let S := ∑ v ∈ Finset.Icc 1 x, ∑ l ∈ rows v (j+1), (l.map (P w)).prod
  have hs : 0 ≤ S := Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => TerminalTail.prod_pos _ _
  have he : S = ∑ v ∈ Finset.Icc 1 x, ∑ l ∈ rows v (j+1), TerminalTail.clipped w x l := by
    refine Finset.sum_congr rfl fun v hv => Finset.sum_congr rfl fun l hl => ?_
    obtain ⟨hp,hu⟩ := Finset.mem_Icc.mp hv
    obtain ⟨hlen,hprod⟩ := (mem hp).mp hl
    have hh := positive hp hl
    cases l with
    | nil => simp at hlen
    | cons q l =>
      have hq := hh q (by simp)
      rw [List.prod_cons] at hprod
      exact (if_pos ((Nat.le_mul_of_pos_left l.prod hq).trans (hprod.le.trans hu))).symm
  have hf : (1:ℝ) ≤ j.factorial := by exact_mod_cast Nat.factorial_pos j
  refine (le_mul_of_one_le_left hs hf).trans ?_
  rw [he]
  exact TerminalTail.restricted w j hx le_rfl

theorem slice (w : ℕ) (hx : 1 ≤ x) (hh : 0 < h) (hl : Real.log x ≤ h)
    (hn : 6*(n:ℝ) ≤ h) (hj : j ∈ Finset.Ico 1 n) :
    (∑ v ∈ Finset.Icc 1 x, (∑ l ∈ rows v j, (l.map (P w)).prod) / h^j) ≤
      6 * x * (2:ℝ)^n / h := by
  obtain ⟨hj,hjn⟩ := Finset.mem_Ico.mp hj
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
  have hk : k ≤ n := by omega
  have hx' := Real.log_nonneg (by exact_mod_cast hx : (1:ℝ) ≤ x)
  have hk' : (k:ℝ) ≤ n := Nat.cast_le.mpr hk
  have hu : Real.log x + 6*k ≤ 2*h := by linarith
  rw [← Finset.sum_div]
  refine (div_le_div_of_nonneg_right ((raw w k hx).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hu _) (by positivity)))
    (by positivity)).trans ?_
  rw [mul_pow,pow_succ,← mul_assoc,mul_comm (h^k) h,mul_div_mul_right _ _ (by positivity)]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by norm_num) hk) (by positivity)) hh.le

theorem bound (w : ℕ) (hx : 1 ≤ x) (hh : 0 < h) (hl : Real.log x ≤ h)
    (hn : 6*(n:ℝ) ≤ h) :
    (∑ v ∈ Finset.Icc 1 x, weight h w n v) ≤ (6 * C n / h) * x := by
  unfold weight
  rw [Finset.sum_comm]
  refine (Finset.sum_le_sum (fun j hj => slice w hx hh hl hn hj)).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul,Nat.card_Ico]
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (show n-1 ≤ n+1 by omega))
    (by positivity)).trans_eq ?_
  unfold C
  ring

end BPSW.MarginTail

#check @BPSW.MarginTail.raw
#check @BPSW.MarginTail.slice
#check @BPSW.MarginTail.bound
#print axioms BPSW.MarginTail.raw
#print axioms BPSW.MarginTail.slice
#print axioms BPSW.MarginTail.bound
