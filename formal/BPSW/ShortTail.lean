import BPSW.ShortBlock
import BPSW.ShortPair

set_option Elab.async false
set_option maxHeartbeats 480000
open scoped BigOperators Classical
open Real BPSW.ShortBlock BPSW.ShortPair

namespace BPSW.ShortTail

variable {S : Finset ℕ} {g : ℕ → ℝ}

theorem coefficient (r : ℕ) (hg : ∀ i ∈ S, 0 ≤ g i) :
    4^(r+1) * extra S g r ≤ ∏ i ∈ S, (1 + 4*g i) := by
  rw [extra,Finset.mul_sum,Finset.prod_one_add]
  have hsub : S.powersetCard (r+1) ⊆ S.powerset := fun _ h =>
    Finset.mem_powerset.mpr (Finset.mem_powersetCard.mp h).1
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hsub ?_)
  · refine le_of_eq (Finset.sum_congr rfl fun s hs => ?_)
    rw [Finset.prod_mul_distrib,Finset.prod_const,(Finset.mem_powersetCard.mp hs).2]
  · intro s hs _
    exact Finset.prod_nonneg fun i hi => mul_nonneg (by norm_num)
      (hg i (Finset.mem_powerset.mp hs hi))

theorem single {x : ℝ} (h : 0 ≤ x) (h' : x ≤ 1/2) :
    1+4*x ≤ exp (6*x) * (1-x) := by
  rw [show 6*x = 4*x + 2*x by ring,Real.exp_add,mul_assoc]
  have hh : 1 ≤ exp (2*x) * (1-x) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (Real.add_one_le_exp (2*x)) (by linarith))
    nlinarith
  exact le_trans (by linarith only [Real.add_one_le_exp (4*x)] : 1+4*x ≤ exp (4*x))
    (le_mul_of_one_le_right (Real.exp_pos _).le hh)

noncomputable def fee (r : ℕ) := exp 216 / 4^r

theorem error (r : ℕ) (hg : ∀ i ∈ S, 0 ≤ g i ∧ g i ≤ 1/2)
    (hs : (∑ i ∈ S, g i) ≤ 36) :
    extra S g r ≤ fee (r+1) * model S g := by
  rw [fee,div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_comm]
  refine (coefficient r (fun i hi => (hg i hi).1)).trans ?_
  calc
    _ ≤ ∏ i ∈ S, (exp (6*g i) * (1-g i)) :=
      Finset.prod_le_prod (fun i hi => by have h := (hg i hi).1; positivity)
        (fun i hi => single (hg i hi).1 (hg i hi).2)
    _ ≤ _ := by
      rw [Finset.prod_mul_distrib,← Real.exp_sum,← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith))
        (Finset.prod_nonneg fun i hi => by have h := (hg i hi).2; linarith)

end BPSW.ShortTail

#check @BPSW.ShortTail.coefficient
#check @BPSW.ShortTail.single
#check @BPSW.ShortTail.error
#print axioms BPSW.ShortTail.coefficient
#print axioms BPSW.ShortTail.single
#print axioms BPSW.ShortTail.error
