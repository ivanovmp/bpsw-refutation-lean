import BPSW.ShortRange

set_option Elab.async false
set_option maxHeartbeats 480000
open scoped BigOperators Classical
open BPSW.ShortPair BPSW.ShortJoin BPSW.ShortRange

namespace BPSW.ShortCount

variable {α : Type*} {M z : ℕ} {S : Finset ℕ}

noncomputable def test (F : α → Finset ℕ) (x : α) (i : ℕ) : ℝ :=
  if i ∈ F x then 1 else 0

noncomputable def price (X : Finset α) (w : α → ℝ) (F : α → Finset ℕ) (S : Finset ℕ) :=
  ∑ x ∈ X, if S ⊆ F x then w x else 0

noncomputable def count (X : Finset α) (w : α → ℝ) (F : α → Finset ℕ) (S : Finset ℕ) :=
  ∑ x ∈ X, if Disjoint S (F x) then w x else 0

noncomputable def total (A : Family) (v : Finset ℕ → ℝ) :=
  ∑ U ∈ A, (-1 : ℝ)^U.card * v U

theorem indicator (F : α → Finset ℕ) (x : α) (S : Finset ℕ) :
    (∏ i ∈ S, test F x i) = if S ⊆ F x then 1 else 0 := by
  split
  · next h => exact Finset.prod_eq_one fun i hi => if_pos (h hi)
  · next h =>
      obtain ⟨i,hi,hu⟩ := Finset.not_subset.mp h
      exact Finset.prod_eq_zero hi (if_neg hu)

theorem avoid (F : α → Finset ℕ) (x : α) (S : Finset ℕ) :
    model S (test F x) = if Disjoint S (F x) then 1 else 0 := by
  split
  · next h =>
      exact Finset.prod_eq_one fun i hi => by
        simp [test,Finset.disjoint_left.mp h hi]
  · next h =>
      obtain ⟨i,hi,hu⟩ := Finset.not_disjoint_iff.mp h
      exact Finset.prod_eq_zero hi (by simp [test,hu])

theorem expand (A : Family) (X : Finset α) (w : α → ℝ) (F : α → Finset ℕ) :
    total A (price X w F) = ∑ x ∈ X, w x * eval A (test F x) := by
  simp only [total,price,Finset.mul_sum,eval]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun U _ => ?_
  rw [Finset.prod_neg,indicator]
  split <;> ring

theorem envelope (a : Pack S M z) (ha : Valid a) (X : Finset α)
    (w : α → ℝ) (hw : ∀ x ∈ X, 0 ≤ w x) (F : α → Finset ℕ) :
    total (lower a) (price X w F) ≤ count X w F S ∧
    count X w F S ≤ total a.U (price X w F) := by
  have he : count X w F S = ∑ x ∈ X, w x * model S (test F x) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [avoid]
    split <;> simp
  rw [he,expand,expand]
  have h (x : α) := ha (test F x) (fun i _ => by unfold test; split <;> norm_num)
  constructor
  · refine Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_left ?_ (hw x hx)
    rw [lower,ShortJoin.add a.dis]
    linarith only [(h x).lo]
  · exact Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (h x).hi (hw x hx)

theorem discrepancy (A : Family) (v : Finset ℕ → ℝ) (g : ℕ → ℝ) (m : ℝ) :
    |total A v - m * eval A g| ≤ ∑ U ∈ A, |v U - m * ∏ i ∈ U, g i| := by
  rw [total,eval,Finset.mul_sum,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
  refine Finset.sum_congr rfl fun U _ => ?_
  rw [Finset.prod_neg,mul_left_comm m,← mul_sub,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]

end BPSW.ShortCount

#check @BPSW.ShortCount.indicator
#check @BPSW.ShortCount.avoid
#check @BPSW.ShortCount.expand
#check @BPSW.ShortCount.envelope
#check @BPSW.ShortCount.discrepancy
#print axioms BPSW.ShortCount.indicator
#print axioms BPSW.ShortCount.avoid
#print axioms BPSW.ShortCount.expand
#print axioms BPSW.ShortCount.envelope
#print axioms BPSW.ShortCount.discrepancy
