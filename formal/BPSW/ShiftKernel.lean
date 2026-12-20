import BPSW.ShiftLayer

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical
open Filter BPSW.SlotRows BPSW.SlotReplace BPSW.MassConvolution BPSW.SlotJoin BPSW.SlotTelescoping BPSW.SlotIndex

namespace BPSW.ShiftKernel


open BPSW.ShiftLayer

noncomputable def Utest (n m j i : ℕ) (H : Test) : Test := fun l =>
  if j+1 < n then (Real.log (entry i l)/Real.log m) * H l else 0

noncomputable def Vtest (j i : ℕ) (H : Test) : Test := fun l =>
  if i = 0 then 0 else H (merge (i-1) l) / j

noncomputable def kernel (n m j i : ℕ) (H : ℕ → Test) : Test := fun l =>
  Utest n m j i (H (j+1)) l - Vtest j i (H j) l

variable {j : ℕ} (P U : Weight) (m n : ℕ)

theorem upper (hj : 1 ≤ j) (H : Test) :
    (if j+1 < n then front P U m (j+1) H else 0) =
    SlotTelescoping.norm m (j+1) *
      ∑ i ∈ Finset.range (j+1), marked P (P-U) m (j+1) i (Utest n m j i H) := by
  by_cases hn : j+1 < n
  · rw [if_pos hn,front,first,if_neg (by omega : j+1 ≠ 1),Finset.sum_mul,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [marked,marked,Finset.sum_mul,Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Utest,if_pos hn,part]
    ring
  simp [hn,marked,Utest]

theorem lower (hj : 1 ≤ j) (H : Test) :
    back P U m j H =
    SlotTelescoping.norm m (j+1) *
      ∑ i ∈ Finset.range (j+1), marked P (P-U) m (j+1) i (Vtest j i H) := by
  have he : SlotTelescoping.norm m (j+1) =
      j * (SlotTelescoping.norm m j / Real.log m) := by
    have hf : j.factorial = j*(j-1).factorial := by
      obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
      exact Nat.factorial_succ i
    rw [SlotTelescoping.norm,SlotTelescoping.norm,Nat.add_sub_cancel,hf,Nat.cast_mul,pow_succ]
    ring
  have hz : marked P (P-U) m (j+1) 0 (Vtest j 0 H) = 0 := by simp [marked,Vtest]
  rw [Finset.sum_range_succ',hz,add_zero,he,back,Finset.sum_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [marked,marked,Finset.sum_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Vtest,if_neg (by omega : i+1 ≠ 0),Nat.add_sub_cancel,Function.comp_apply]
  have hp : (j:ℝ) ≠ 0 := by exact_mod_cast (show j ≠ 0 by omega)
  field_simp

theorem combine (hj : 1 ≤ j) (H : ℕ → Test) :
    (if j+1 < n then front P U m (j+1) (H (j+1)) else 0) - back P U m j (H j) =
    SlotTelescoping.norm m (j+1) *
      ∑ i ∈ Finset.range (j+1), marked P (P-U) m (j+1) i (kernel n m j i H) := by
  rw [upper P U m n hj,lower P U m hj,← mul_sub,← Finset.sum_sub_distrib]
  simp only [marked,kernel,mul_sub,Finset.sum_sub_distrib]

end BPSW.ShiftKernel

#check @BPSW.ShiftKernel.upper
#check @BPSW.ShiftKernel.lower
#check @BPSW.ShiftKernel.combine
#print axioms BPSW.ShiftKernel.upper
#print axioms BPSW.ShiftKernel.lower
#print axioms BPSW.ShiftKernel.combine
