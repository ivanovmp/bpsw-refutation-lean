import BPSW.SlotDivisors

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical
open Filter BPSW.SlotRows BPSW.SlotIndex BPSW.SlotAxis BPSW.MassConvolution

namespace BPSW.SlotProduct


open BPSW.SlotReplace BPSW.SlotDivisors

variable {m w i j : ℕ} {c B : ℝ}

theorem sum_other (w : ℕ) (hm : 0 < m) (hj : 1 ≤ j) (hi : i < j) :
    (∑ l ∈ rows m j, others (P w) i l) ≤ Real.log m ^ (j-1) := by
  induction j, hj using Nat.le_induction generalizing i with
  | base =>
    have he : rows m 1 = {[m]} := by
      ext l
      rw [mem hm,Finset.mem_singleton]
      constructor
      · rintro ⟨hl,hh⟩
        obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp hl
        simpa using hh
      · rintro rfl; simp
    simp [he,show i = 0 by omega,others]
  | succ j hj ih =>
    have he : i-1 < j := by omega
    rw [← sum_expand hm he]
    refine le_trans (Finset.sum_le_sum fun l hl => SlotDivisors.step w hm hl he i
      (by omega)) ?_
    rw [← Finset.sum_mul,show j+1-1 = j-1+1 by omega,pow_succ]
    exact mul_le_mul_of_nonneg_right (ih he)
      (Real.log_nonneg (by exact_mod_cast (show 1 ≤ m from hm)))

def HasSquare (w m : ℕ) := ∃ p : ℕ, p.Prime ∧ w < p ∧ p^2 ∣ m

noncomputable def fee (w m : ℕ) (c : ℝ) :=
  if HasSquare w m then c else 0

theorem residual {a : ℕ} (w : ℕ) (hc : 0 ≤ c) (ha : a ∈ m.divisors) :
    |SlotReplace.rem (P w) (fun d => U w d c) a| ≤ fee w m c * Real.log m := by
  have hp := Nat.pos_of_mem_divisors ha
  have hd := (Nat.mem_divisors.mp ha).1
  have hm := Nat.pos_of_ne_zero (Nat.mem_divisors.mp ha).2
  obtain ⟨hl,hu⟩ := MassConvolution.bound (w := w) hp hc
  rw [SlotReplace.rem,abs_of_nonneg hl]
  refine hu.trans ?_
  split
  · next h =>
    obtain ⟨p,hp',hw,h⟩ := h
    rw [fee,if_pos (show HasSquare w m from ⟨p,hp',hw,h.trans hd⟩)]
    exact mul_le_mul (by unfold U; split <;> first | exact le_rfl | exact hc)
      (Real.log_le_log (by positivity) (Nat.cast_le.mpr (Nat.le_of_dvd hm hd)))
      (Real.log_nonneg (by exact_mod_cast (show 1 ≤ a from hp))) hc
  · exact mul_nonneg (by unfold fee; split <;> positivity)
      (Real.log_nonneg (by exact_mod_cast (show 1 ≤ m from hm)))

theorem bound (w : ℕ) (hm : 1 < m) (hj : 1 ≤ j) (hi : i < j)
    (hc : 0 ≤ c) (hb : 0 ≤ B) (H : Test)
    (hh : ∀ l ∈ rows m j, |H l| ≤ B) :
    |marked (P w) (SlotReplace.rem (P w) (fun d => U w d c)) m j i H| ≤
      Real.log m ^ j * fee w m c * B := by
  have hm' : 0 < m := by omega
  have hl := Real.log_pos (show (1:ℝ) < m by exact_mod_cast hm)
  have hf : 0 ≤ fee w m c := by unfold fee; split <;> positivity
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  calc
    _ ≤ ∑ l ∈ rows m j, others (P w) i l * (fee w m c * Real.log m) * B := by
      refine Finset.sum_le_sum fun l h => ?_
      rw [abs_mul,abs_mul,abs_of_nonneg (pos w i l)]
      exact mul_le_mul (mul_le_mul_of_nonneg_left
        (residual w hc (member hm' h hi)) (pos w i l)) (hh l h) (abs_nonneg _)
        (mul_nonneg (pos w i l) (by positivity))
    _ ≤ _ := by
      rw [← Finset.sum_mul,← Finset.sum_mul]
      refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (sum_other w hm' hj hi) (by positivity)) hb).trans_eq ?_
      rw [mul_comm (fee w m c),← mul_assoc,← pow_succ,Nat.sub_add_cancel hj]

end BPSW.SlotProduct

#check @BPSW.SlotProduct.sum_other
#check @BPSW.SlotProduct.residual
#check @BPSW.SlotProduct.bound
#print axioms BPSW.SlotProduct.sum_other
#print axioms BPSW.SlotProduct.residual
#print axioms BPSW.SlotProduct.bound
