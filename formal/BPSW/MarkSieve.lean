import BPSW.MarkCost
import BPSW.PrimeSift

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical
open Filter BPSW.MasterCrt BPSW.ShortCount

namespace BPSW.MarkSieve


open BPSW.ShortJoin BPSW.ShortPair BPSW.ShortSieve BPSW.PrimeMask BPSW.MarkSplit BPSW.MarkModel

variable {P : Finset ℕ} {v A B z M : ℕ}

theorem error (s : Pack (mask 1 z) M z) (hab : A ≤ B) (hv : ∀ p ∈ P, ¬p ∣ v) :
    err s.U (price (Finset.Ioc A B) (fun _ => 1) (bad P v))
      (g P) ((B:ℝ)-A) ≤ (M:ℝ)^2 := by
  calc
    _ ≤ ∑ _V ∈ s.U, (M:ℝ) := by
      refine Finset.sum_le_sum fun V hV => ?_
      have hp : Primes V := fun p h => (prime 1 z) p (s.iu _ hV h)
      exact (MarkCost.bound hab hp hv).trans (Nat.cast_le.mpr (s.lu _ hV))
    _ ≤ _ := by
      rw [Finset.sum_const,nsmul_eq_mul,sq]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
        (PrimeSift.length s (prime 1 z))) (Nat.cast_nonneg _)

theorem bound (hab : A ≤ B) (hz : 1 ≤ z) (hsub : P ⊆ mask 1 z)
    (hP : ∀ p ∈ P, 5 ≤ p) (hv : ∀ p ∈ P, ¬p ∣ v) :
    count (Finset.Ioc A B) (fun _ => 1) (bad P v) (mask 1 z) ≤
      2 * ((B:ℝ)-A) * MassClass.V z * E P + (z:ℝ)^880 := by
  obtain ⟨s,h,herr⟩ := uniform z hz (mask 1 z) (prime 1 z) (fun _ hr => (mem.mp hr).2.1)
    218 ⟨109,rfl⟩ (g P) (fun _ hr => MarkModel.limits hP hr)
  have he := SieveMain.fee_le (by decide : 217 ≤ 218)
  have hn := sub_nonneg.mpr (Nat.cast_le.mpr hab : (A:ℝ) ≤ B)
  have hg (r) (hr : r ∈ mask 1 z) : 0 ≤ g P r ∧ g P r ≤ 1 :=
    ⟨(MarkModel.limits hP hr).1,(MarkModel.limits hP hr).2.1.trans (by norm_num)⟩

  have hh := (estimate s h herr (by linarith only [he]) hg hn
    (Finset.Ioc A B) (fun _ => 1) (fun _ _ => zero_le_one) (bad P v)).2
  have hp : 0 ≤ model (mask 1 z) (g P) :=
    Finset.prod_nonneg fun r hr => sub_nonneg.mpr (hg r hr).2
  have hdiv : model (mask 1 z) (g P) / (1 - ShortTail.fee 218) ≤ 2 * model (mask 1 z) (g P) := by
    rw [div_le_iff₀ (by linarith only [he])]
    nlinarith only [mul_le_mul_of_nonneg_right he hp]
  refine hh.trans (add_le_add ((mul_le_mul_of_nonneg_left hdiv hn).trans_eq ?_)
    ((error s hab hv).trans_eq ?_))
  · rw [MarkModel.model_eq hsub hP]
    ring
  · rw [Nat.cast_pow,← pow_mul]

end BPSW.MarkSieve

#check @BPSW.MarkSieve.error
#check @BPSW.MarkSieve.bound
#print axioms BPSW.MarkSieve.error
#print axioms BPSW.MarkSieve.bound
