import BPSW.TerminalVariance
import BPSW.TerminalPrefix

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical
open Filter BPSW.SlotRows BPSW.SlotIndex BPSW.TerminalMean BPSW.TerminalClip

namespace BPSW.TerminalDistance


open BPSW.TerminalTheta BPSW.TerminalCovariance BPSW.TerminalMoment
open BPSW.TerminalVariance BPSW.TerminalPrefix

def base (n : ℕ) := List.replicate n 2
noncomputable def dist (n : ℕ) : Func := fun m l => D m (2^n) n l (base n)

variable {n k i N : ℕ} {ε : ℝ}

theorem valid (n : ℕ) : base n ∈ rows (2^n) n := by
  rw [mem (by positivity : 0 < (2:ℕ)^n)]
  simp [base,List.prod_replicate]

theorem reference (hi : i < n) :
    θ i (2^n) (base n) = 1/n := by
  have he : entry i (base n) = 2 := by
    simp [entry,base,hi]
  rw [θ,he,Nat.cast_pow,Real.log_pow]
  have h : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hz : 0 < Real.log (↑(2:ℕ):ℝ) := Real.log_pos (by norm_num)
  field_simp

private theorem abs_est (y : ℝ) (h : 0 < ε) : |y| ≤ ε*1 + (1/ε)*y^2 := by
  rw [mul_one,one_div,inv_mul_eq_div,← sub_le_iff_le_add',le_div_iff₀ h]
  nlinarith only [sq_nonneg (|y|-ε),sq_abs y,mul_nonneg (abs_nonneg y) h.le]

theorem estimate (w : ℕ) (hN : 2 ≤ N) (hn : 0 < n) (h : 0 < ε) :
    μ N w n (dist n) ≤ (↑(n-1:ℕ):ℝ) *
      (ε*μ N w n (fun _ _ => 1) + (1/ε)*μ N w n (energy n)) := by
  rw [show (↑(n-1:ℕ):ℝ) *
      (ε*μ N w n (fun _ _ => 1) + (1/ε)*μ N w n (energy n)) =
      ∑ _ ∈ Finset.range (n-1), (ε*μ N w n (fun _ _ => 1) + (1/ε)*μ N w n (energy n)) by
        rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]]
  unfold dist D
  rw [TerminalMean.sum]
  refine Finset.sum_le_sum fun k hk => ?_
  have hk' : k+1 ≤ n := by have := Finset.mem_range.mp hk; omega
  have he : μ N w n (fun m l => |TerminalPrefix.prefix m l (k+1) -
      TerminalPrefix.prefix (2^n) (base n) (k+1)|) ≤
      μ N w n (fun m l => ε*1 + (1/ε)*dev n (k+1) m l ^ 2) := by
    refine TerminalMean.mono hN fun m _ l _ => ?_
    have ht : TerminalPrefix.prefix m l (k+1) -
        TerminalPrefix.prefix (2^n) (base n) (k+1) = dev n (k+1) m l := by
      rw [TerminalPrefix.prefix,TerminalPrefix.prefix,← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      change θ i m l - θ i (2^n) (base n) = θ i m l - 1/n
      rw [reference ((Finset.mem_range.mp hi).trans_le hk')]
    rw [ht]
    exact abs_est _ h
  rw [TerminalMean.add,TerminalMean.mul,TerminalMean.mul] at he
  exact he.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (partial_bound w hN hn hk') (by positivity)))

end BPSW.TerminalDistance

#check @BPSW.TerminalDistance.valid
#check @BPSW.TerminalDistance.reference
#check @BPSW.TerminalDistance.estimate
#print axioms BPSW.TerminalDistance.valid
#print axioms BPSW.TerminalDistance.reference
#print axioms BPSW.TerminalDistance.estimate
