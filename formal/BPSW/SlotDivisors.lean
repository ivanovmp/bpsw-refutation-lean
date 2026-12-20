import BPSW.SlotSum

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical
open Filter BPSW.SlotRows BPSW.SlotIndex BPSW.SlotAxis BPSW.MassConvolution

namespace BPSW.SlotDivisors


variable {m w i j : ℕ} {l : List ℕ}

theorem nonneg (w q : ℕ) : 0 ≤ P w q := by
  unfold P
  split
  · next h => exact Real.log_nonneg (by exact_mod_cast h.1.one_le)
  exact le_rfl

theorem pos (w i : ℕ) (l : List ℕ) : 0 ≤ others (P w) i l := by
  induction i generalizing l with
  | zero =>
    cases l with
    | nil => simp [others]
    | cons x l =>
      rw [others]
      induction l with
      | nil => simp
      | cons a l ih => exact mul_nonneg (nonneg w a) ih
  | succ i ih =>
    cases l with
    | nil => simp [others]
    | cons x l => exact mul_nonneg (nonneg w x) (ih l)

theorem member (hm : 0 < m) (hl : l ∈ rows m j) (hi : i < j) : entry i l ∈ m.divisors := by
  obtain ⟨hl,he⟩ := (mem hm).mp hl
  have hh : i < l.length := hi.trans_eq hl.symm
  have h : entry i l ∈ l := by
    rw [entry,List.getElem?_eq_getElem hh,Option.getD_some]
    exact List.getElem_mem hh
  exact Nat.mem_divisors.mpr ⟨he ▸ List.dvd_prod h,hm.ne'⟩

theorem logs (w : ℕ) (hm : 0 < m) :
    (∑ d ∈ m.divisors, P w d) ≤ Real.log m := by
  have hs : MassRough.small 0 = ∅ := by simp [MassRough.small]
  have he := (MassConvolution.bound (w := 0) hm (by norm_num : (0:ℝ) ≤ 1)).1
  simp only [U,hs,Finset.disjoint_empty_left,if_true,mul_one,one_mul] at he
  refine le_trans (Finset.sum_le_sum fun d _ => ?_) (sub_nonneg.mp he)
  by_cases h : d.Prime ∧ w < d
  · exact le_of_eq (by rw [P,P,if_pos h,if_pos ⟨h.1,h.1.pos⟩])
  rw [P,if_neg h]
  exact nonneg 0 d

theorem step (w : ℕ) (hm : 0 < m) (hl : l ∈ rows m j) (hi : i < j)
    (k : ℕ) (hk : k = i+1 ∨ (k = 0 ∧ i = 0)) :
    (∑ d ∈ (entry i l).divisors, others (P w) k (splitAtFactor d i l)) ≤
      others (P w) i l * Real.log m := by
  have ha := member hm hl hi
  have hp := Nat.pos_of_mem_divisors ha
  have hh := (logs w hp).trans (Real.log_le_log (by positivity)
    (Nat.cast_le.mpr (Nat.le_of_dvd hm (Nat.mem_divisors.mp ha).1)))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hh (pos w i l))
  rcases hk with rfl|⟨rfl,rfl⟩
  · rw [Finset.mul_sum]
    refine le_of_eq (Finset.sum_congr rfl fun d _ => ?_)
    have he := factor (d := d) (P w) (fun _ => 1) (hi.trans_eq ((mem hm).mp hl).1.symm)
    simpa only [mul_one] using he
  · cases l with
    | nil => have := ((mem hm).mp hl).1; simp at this; omega
    | cons a l =>
      simp only [entry,List.getElem?_cons_zero,Option.getD_some,splitAtFactor,others,
        List.map_cons,List.prod_cons,← Finset.sum_mul,Nat.sum_div_divisors]
      exact le_of_eq (mul_comm _ _)

end BPSW.SlotDivisors

#check @BPSW.SlotDivisors.nonneg
#check @BPSW.SlotDivisors.pos
#check @BPSW.SlotDivisors.member
#check @BPSW.SlotDivisors.logs
#check @BPSW.SlotDivisors.step
#print axioms BPSW.SlotDivisors.nonneg
#print axioms BPSW.SlotDivisors.pos
#print axioms BPSW.SlotDivisors.member
#print axioms BPSW.SlotDivisors.logs
#print axioms BPSW.SlotDivisors.step
