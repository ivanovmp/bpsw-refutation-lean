import BPSW.ShortTruncate
import BPSW.ShortMertensSharp

set_option Elab.async false
set_option maxHeartbeats 560000
open scoped BigOperators Classical
open Real BPSW.MasterCrt BPSW.SievePaid BPSW.SieveScreen
open BPSW.ShortPair BPSW.ShortTail BPSW.ShortLogMoment

namespace BPSW.SieveMain

noncomputable def factor (z : ℕ) := 2 * (2 * (1 + 48 * log z))^2

theorem fee_le {r : ℕ} (hr : 217 ≤ r) : fee r ≤ 1/2 := by
  have hh : exp (1/2) ≤ 2 := by
    have hu := Real.add_one_le_exp (-(1/2))
    rw [Real.exp_neg] at hu
    have hv : 1/2 ≤ (exp (1/2))⁻¹ := by linarith
    rw [le_inv_comm₀ (by norm_num) (Real.exp_pos _)] at hv
    norm_num at hv
    exact hv
  have he : exp 216 ≤ (4:ℝ)^216 := by
    rw [show (216 : ℝ) = (216 : ℕ) * ((2:ℕ) * (1/2:ℝ)) by norm_num,
      Real.exp_nat_mul,Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity)
      ((pow_le_pow_left₀ (Real.exp_pos _).le hh 2).trans (by norm_num)) _
  rw [fee,div_le_div_iff₀ (by positivity) (by norm_num),one_mul]
  refine le_trans (mul_le_mul_of_nonneg_right he (by norm_num)) ?_
  refine le_trans ?_ (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4) hr)
  rw [show 217 = 216 + 1 by rfl,pow_succ]
  exact mul_le_mul_of_nonneg_left (by norm_num) (by positivity)

variable {d z r : ℕ}

theorem factor_pos (hz : 1 < z) : 0 < factor z := by
  have h := Real.log_pos (by exact_mod_cast hz : (1:ℝ) < z)
  unfold factor
  positivity

theorem main (hd : small ∣ d) (P : ℕ) (Q : Finset ℕ) (hz : 1 < z) :
    1 ≤ factor z * model (primes d P z Q) density := by
  let S := primes d P z Q
  have hp : Primes S := fun p h => (Finset.mem_filter.mp h).2.1
  have hs (p) (h : p ∈ S) : p ≤ z := Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp h).1)
  have hh (p) (h : p ∈ S) : 15 ≤ p ∧ p ≤ z := by
    refine ⟨?_,hs p h⟩
    by_contra! hlt
    have hu : p ∣ small := by
      have hb : ∀ i : Fin 15, i.val.Prime → i.val ∣ small := by decide
      exact hb ⟨p,hlt⟩ (hp p h)
    exact (Finset.mem_filter.mp h).2.2.1 (hu.trans hd)
  have hm : 0 ≤ model S density := by
    refine Finset.prod_nonneg fun p h => sub_nonneg.mpr ?_
    exact (local_bounds ((by decide : 12 ∣ small).trans hd) h).2.1.trans (by norm_num)
  exact (ShortMertensSharp.compare S z hh).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (ShortLogMoment.pos S) (ShortTruncate.mertens hz hp hs) 2)
        (by norm_num)) hm)

end BPSW.SieveMain

#check @BPSW.SieveMain.fee_le
#check @BPSW.SieveMain.factor_pos
#check @BPSW.SieveMain.main
#print axioms BPSW.SieveMain.fee_le
#print axioms BPSW.SieveMain.factor_pos
#print axioms BPSW.SieveMain.main
