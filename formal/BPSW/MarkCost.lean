import BPSW.MarkFiber
import BPSW.MarkModel

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical
open Filter BPSW.MasterCrt BPSW.ShortCount

namespace BPSW.MarkCost


open BPSW.MarkSplit BPSW.PrimeModel BPSW.MarkModel

variable {V P : Finset ℕ} {v A B : ℕ}

theorem identity (V P : Finset ℕ) (d : ℝ) :
    d * (∏ p ∈ V, g P p) =
      ∑ _T ∈ (V ∩ P).powerset, d * ∏ p ∈ V, inv p := by
  have he : V.filter (fun p => p ∈ P) = V ∩ P := by ext; simp
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_powerset,Nat.cast_pow,Nat.cast_ofNat]
  unfold g
  rw [Finset.prod_mul_distrib,← Finset.prod_filter,he,Finset.prod_const]
  ring

theorem bound (hab : A ≤ B) (hp : Primes V) (hv : ∀ p ∈ P, ¬p ∣ v) :
    |price (Finset.Ioc A B) (fun _ => 1) (bad P v) V -
      ((B:ℝ)-A) * ∏ p ∈ V, g P p| ≤ (modulus V:ℝ) := by
  rw [MarkSplit.split,identity,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have h (T : Finset ℕ) (ht : T ∈ (V ∩ P).powerset) :
      |cost (Finset.Ioc A B) v V T - ((B:ℝ)-A) * ∏ p ∈ V, inv p| ≤ 1 := by
    have hh := Finset.mem_powerset.mp ht
    exact MarkFiber.bound hab hp (fun _ h => (Finset.mem_inter.mp (hh h)).1)
      (fun p h => hv p (Finset.mem_inter.mp (hh h)).2)
  refine (Finset.sum_le_sum h).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul,mul_one,Finset.card_powerset,Nat.cast_le]
  have hl : (V ∩ P).card ≤ V.card := Finset.card_le_card Finset.inter_subset_left
  refine (Nat.pow_le_pow_right (by decide : 0 < 2) hl).trans ?_
  rw [← Finset.prod_const]
  exact Finset.prod_le_prod (fun _ _ => Nat.zero_le _) fun p h => (hp p h).two_le

end BPSW.MarkCost

#check @BPSW.MarkCost.identity
#check @BPSW.MarkCost.bound
#print axioms BPSW.MarkCost.identity
#print axioms BPSW.MarkCost.bound
