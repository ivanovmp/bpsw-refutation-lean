import BPSW.SlotIndex
import BPSW.MassConvolution

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical
open BPSW.SlotRows BPSW.SlotIndex

namespace BPSW.SlotAxis


noncomputable def others (P : ℕ → ℝ) : ℕ → List ℕ → ℝ
  | _, [] => 1
  | 0, _ :: l => (l.map P).prod
  | i+1, a :: l => P a * others P i l

variable {l : List ℕ} {m i d j : ℕ}

theorem restore (P : ℕ → ℝ) (hi : i < l.length) :
    others P i l * P (entry i l) = (l.map P).prod := by
  induction i generalizing l with
  | zero =>
    cases l with
    | nil => simp at hi
    | cons x l => simp [others,entry,mul_comm]
  | succ i ih =>
    cases l with
    | nil => simp at hi
    | cons x l =>
      simp only [List.length_cons,Nat.succ_lt_succ_iff] at hi
      rw [others,mul_assoc]
      exact congrArg (P x * ·) (ih hi)

theorem factor (P U : ℕ → ℝ) (hi : i < l.length) :
    others P (i+1) (splitAtFactor d i l) * U (entry (i+1) (splitAtFactor d i l)) =
      others P i l * (P d * U (entry i l / d)) := by
  induction i generalizing l with
  | zero =>
    cases l with
    | nil => simp at hi
    | cons x l =>
      simp only [others,splitAtFactor,entry,List.getElem?_cons_succ,List.getElem?_cons_zero,
        Option.getD_some]
      ring
  | succ i ih =>
    cases l with
    | nil => simp at hi
    | cons x l =>
      simp only [List.length_cons,Nat.succ_lt_succ_iff] at hi
      rw [splitAtFactor,others,others,mul_assoc,mul_assoc (P x) (others P i l)]
      exact congrArg (P x * ·) (ih hi)

private theorem logs (h : ∀ a ∈ l, 0 < a) :
    (∑ i ∈ Finset.range l.length, Real.log (entry i l)) = Real.log l.prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha := h a (by simp)
    have hl : ∀ x ∈ l, 0 < x := fun x hx => h x (List.mem_cons_of_mem _ hx)
    have hp : l.prod ≠ 0 := by
      intro he
      exact (lt_irrefl 0) (hl 0 (List.prod_eq_zero_iff.mp he))
    rw [List.length_cons,Finset.sum_range_succ',List.prod_cons,Nat.cast_mul,
      Real.log_mul (by positivity) (by exact_mod_cast hp),add_comm]
    exact congrArg (Real.log a + ·) (ih hl)

theorem log_sum (hm : 0 < m) (h : l ∈ rows m j) :
    (∑ i ∈ Finset.range j, Real.log (entry i l)) = Real.log m := by
  obtain ⟨hl,he⟩ := (mem hm).mp h
  rw [← hl,logs (positive hm h),he]

end BPSW.SlotAxis

#check @BPSW.SlotAxis.restore
#check @BPSW.SlotAxis.factor
#check @BPSW.SlotAxis.log_sum
#print axioms BPSW.SlotAxis.restore
#print axioms BPSW.SlotAxis.factor
#print axioms BPSW.SlotAxis.log_sum
