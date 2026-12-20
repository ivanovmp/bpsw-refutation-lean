import BPSW.MarkAvoid
import BPSW.MarkSieve
import BPSW.FreezeDelta
import BPSW.SlotPrice

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical
open Filter BPSW.MasterCrt BPSW.ShortCount

namespace BPSW.MarkMissing


open BPSW.MarkSplit BPSW.MarkModel BPSW.MarkAvoid BPSW.PrimeMask BPSW.MassClass
open BPSW.SlotPrice BPSW.MassConvolution BPSW.ShiftTriangle

variable {S : Finset ℕ} {u v w z B : ℕ} {h : ℝ}

theorem point (hw : 1 < w) (hz : z < u) (hh : Real.log u ≤ h) :
    (if miss S u v then |delta w (C w) u| else 0) ≤
      h * (if Disjoint (mask 1 z) (bad S v u) then 1 else 0) +
      C w * (if Disjoint (mask 1 w) (bad S v u) then 1 else 0) := by
  have hc : 0 ≤ C w := div_nonneg zero_le_one (SlotEuler.upper hw).1.le
  have hp : 0 ≤ h := (Real.log_nonneg (by exact_mod_cast (show 1 ≤ u by omega))).trans hh
  by_cases hm : miss S u v
  · rw [if_pos hm,delta,Pi.sub_apply]
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_of_nonneg (SlotDivisors.nonneg _ _),P]
      split
      · next hq => rw [if_pos (MarkAvoid.prime hm hq.1 hz),mul_one]; exact hh
      split <;> simp [hp]
    · rw [U]
      split
      · next hq => rw [if_pos (MarkAvoid.rough hm hq),mul_one,abs_of_nonneg hc]
      rw [abs_zero]
      split <;> simp [hc]
  rw [if_neg hm]
  split_ifs <;> positivity

theorem bound (hw : 1 < w) (hz : w ≤ z) (hb : z ≤ B) (hh : Real.log B ≤ h)
    (hs : S ⊆ mask 1 w) (hp : ∀ p ∈ S, 5 ≤ p) (hv : ∀ p ∈ S, ¬p ∣ v) :
    (∑ u ∈ Finset.Ioc z B, if miss S u v then |delta w (C w) u| else 0) ≤
      2 * B * (h * V z + 1) * E S + h * (z:ℝ)^880 + C w * (w:ℝ)^880 := by
  have hc : 0 ≤ C w := div_nonneg zero_le_one (SlotEuler.upper hw).1.le
  have hh' : 0 ≤ h := (Real.log_nonneg (by exact_mod_cast (show 1 ≤ B by omega))).trans hh
  have hs' : S ⊆ mask 1 z := by
    intro p h
    obtain ⟨h1,h2,h3⟩ := PrimeMask.mem.mp (hs h)
    exact PrimeMask.mem.mpr ⟨h1,h2.trans hz,h3⟩
  have hu (u : ℕ) (hu : u ∈ Finset.Ioc z B) :=
    point (S := S) (v := v) hw (Finset.mem_Ioc.mp hu).1
      ((Real.log_le_log (by exact_mod_cast (Nat.zero_le _).trans_lt (Finset.mem_Ioc.mp hu).1)
        (Nat.cast_le.mpr (Finset.mem_Ioc.mp hu).2)).trans hh)
  refine (Finset.sum_le_sum hu).trans ?_
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
  have h1 := MarkSieve.bound hb (by omega : 1 ≤ z) hs' hp hv
  have h2 := MarkSieve.bound hb (by omega : 1 ≤ w) hs hp hv
  refine (add_le_add (mul_le_mul_of_nonneg_left h1 hh') (mul_le_mul_of_nonneg_left h2 hc)).trans ?_
  have h3 : C w * V w = 1 := div_mul_cancel₀ _ (SlotEuler.upper hw).1.ne'
  have h4 := (SlotEuler.upper (hw.trans_le hz)).1
  have h5 := MarkModel.E_nonneg hp
  have h6 := mul_nonneg (mul_nonneg (Nat.cast_nonneg (α := ℝ) z) hh') (mul_nonneg h4.le h5)
  have h7 := mul_nonneg (Nat.cast_nonneg (α := ℝ) z) h5
  linarith only [congrArg (fun x : ℝ => x * (((B:ℝ)-z) * E S)) h3,h6,h7]

end BPSW.MarkMissing

#check @BPSW.MarkMissing.point
#check @BPSW.MarkMissing.bound
#print axioms BPSW.MarkMissing.point
#print axioms BPSW.MarkMissing.bound
