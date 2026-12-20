import BPSW.TerminalMean

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical
open Filter BPSW.SlotRows BPSW.SlotReplace BPSW.MassConvolution

namespace BPSW.TerminalClip


open BPSW.TerminalMean BPSW.TerminalTail BPSW.MassBox BPSW.SlotTelescoping

variable {N y : ℕ}

noncomputable def test (y : ℕ) : Func := fun _ l => if l.tail.prod ≤ y then 1 else 0

theorem upper (w j : ℕ) (hn : 2 ≤ N) (hy : 1 ≤ y) (hx : y ≤ 2*N) :
    μ N w (j+1) (test y) ≤ 12 * (Real.log (↑(2*N:ℕ):ℝ) / Real.log N) *
      ((Real.log y + 6*j) / Real.log N)^j := by
  let S := Finset.Ioc N (2*N)
  let A (m : ℕ) := ∑ l ∈ rows m (j+1), clipped w y l
  have hp (m : ℕ) : 0 ≤ A m := Finset.sum_nonneg fun l _ => by
    unfold clipped
    split
    · exact prod_pos w l
    exact le_rfl
  have hN : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hl := Real.log_pos (by exact_mod_cast (show 1 < N by omega) : (1:ℝ) < N)
  have hs : 0 ≤ scale N := div_nonneg
    (Real.log_nonneg (by exact_mod_cast (show 1 ≤ 2*N by omega))) hN.le
  have hu (m : ℕ) (hm : m ∈ S) :
      T (P w) m (j+1) (test y m) ≤ A m * ((j.factorial:ℝ) / Real.log N^(j+1)) := by
    have hh := hl.trans_le (Real.log_le_log hN (Nat.cast_le.mpr (Finset.mem_Ioc.mp hm).1.le))
    have he : pureSum (P w) m (j+1) (test y m) = A m := by
      refine Finset.sum_congr rfl fun l _ => ?_
      simp [clipped,test]
    rw [T,he,SlotTelescoping.norm,Nat.add_sub_cancel]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity)
      (by positivity) (pow_le_pow_left₀ hl.le
        (Real.log_le_log hN (Nat.cast_le.mpr (Finset.mem_Ioc.mp hm).1.le)) _)) (hp m)
  have hsub : S ⊆ Finset.Icc 1 (2*N) :=
    fun m h => Finset.mem_Icc.mpr ⟨(Nat.zero_le N).trans_lt (Finset.mem_Ioc.mp h).1,
      (Finset.mem_Ioc.mp h).2⟩
  have hh := Finset.sum_le_sum hu
  rw [← Finset.sum_mul] at hh
  have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub (f := A) (fun m _ _ => hp m)
  have h2 := (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) j.factorial)).trans
    (restricted w j hy hx)
  refine (mul_le_mul_of_nonneg_left hh hs).trans ?_
  rw [← mul_div_assoc,mul_comm _ (j.factorial:ℝ)]
  refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h2 (by positivity)) hs).trans_eq ?_
  rw [scale]
  push_cast
  rw [div_pow,pow_succ]
  field_simp
  ring

end BPSW.TerminalClip

#check @BPSW.TerminalClip.upper
#print axioms BPSW.TerminalClip.upper
