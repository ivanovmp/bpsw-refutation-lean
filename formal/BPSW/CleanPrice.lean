import BPSW.CleanLarge
import BPSW.CutoffPaid
import BPSW.SieveSquares

set_option Elab.async false
set_option maxHeartbeats 850000
open scoped BigOperators Classical
open BPSW.PrimeCharge BPSW.PrimeInput BPSW.PoolCarrier

namespace BPSW.CleanPrice

variable {X Z P D m : ℕ} {I : Finset ℕ} {Y : ℝ}

def either (I : Finset ℕ) (r : ℕ) := I.filter fun i => r ∣ i-1 ∨ r ∣ i+1

def avoid (I : Finset ℕ) (P : ℕ) := if P = 1 then ∅ else either I P

def lowBad (I : Finset ℕ) (Z m : ℕ) :=
  (progression (low Z) m).biUnion (either I)

theorem low_price (h : ∀ i ∈ I, 1 < i ∧ i+1 ≤ X) (hz : Z ≤ X) (hm : 0 < m) :
    ((lowBad I Z m).card:ℝ) ≤ 2*X*((1+Real.log X)/m) := by
  have he (r) (hr : r ∈ low Z) : 1 < r ∧ r ≤ X :=
    ⟨(mem_low.mp hr).1.one_lt,(mem_low.mp hr).2.2.trans hz⟩
  refine le_trans (Nat.cast_le.mpr Finset.card_biUnion_le) ?_
  rw [Nat.cast_sum]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (PoolLarge.reciprocal he hm) (by positivity))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun r hr => ?_
  rw [← mul_div_assoc,mul_one]
  exact CleanLarge.bound (lt_trans Nat.zero_lt_one (he r (Finset.mem_filter.mp hr).1).1) h

theorem price (h : ∀ i ∈ I, 1 < i ∧ i+1 ≤ X) (hi : MasterCrt.Primes I)
    (hz : 0 < Z) (hy : 1 < Y) (hx : Y ≤ (X:ℝ)/Z)
    (hd : 0 < D) (hp : P = 1 ∨ P.Prime ∧ D < P) :
    ((avoid I P).card:ℝ) ≤ 2*(fee X Y / D) + 2*(X:ℝ)/Z := by
  have hf : 0 ≤ fee X Y := by have := Real.log_pos hy; unfold fee; positivity
  rcases hp with rfl|⟨hp,ht⟩
  · rw [avoid,if_pos rfl,Finset.card_empty,Nat.cast_zero]
    positivity
  rw [avoid,if_neg hp.ne_one]
  have hP := hp.pos
  rcases le_or_gt P Z with hu|hu
  · refine le_add_of_le_of_nonneg ?_ (by positivity)
    have hY : Y ≤ (X:ℝ)/P :=
      hx.trans (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
        (Nat.cast_le.mpr hu))
    have single_le (J : Finset ℕ) (hj : J ⊆ I) (a : ℕ) (ha : ∀ i ∈ J, Nat.ModEq P i a) :
        (J.card:ℝ) ≤ fee X Y / D := by
      refine (single a hP hy hY (fun i hh =>
        ⟨hi i (hj hh),(Nat.le_succ i).trans (h i (hj hh)).2,ha i hh⟩)).trans ?_
      rw [Nat.totient_prime hp]
      exact div_le_div_of_nonneg_left hf (Nat.cast_pos.mpr hd) (Nat.cast_le.mpr (by omega))
    rw [either,Finset.filter_or,two_mul]
    refine le_trans (Nat.cast_le.mpr (Finset.card_union_le _ _)) ?_
    rw [Nat.cast_add]
    refine add_le_add (single_le _ (Finset.filter_subset _ _) 1 ?_)
      (single_le _ (Finset.filter_subset _ _) (P-1) ?_)
    · intro i hh
      obtain ⟨hh,he⟩ := Finset.mem_filter.mp hh
      exact ((Nat.modEq_iff_dvd' (h i hh).1.le).mpr he).symm
    intro i hh
    apply Nat.ModEq.add_right_cancel' 1
    rw [Nat.sub_add_cancel hP]
    exact (Nat.modEq_zero_iff_dvd.mpr (Finset.mem_filter.mp hh).2).trans
      (Nat.modEq_zero_iff_dvd.mpr dvd_rfl).symm
  exact le_add_of_nonneg_of_le (by positivity) ((CleanLarge.bound hP h).trans
    (div_le_div_of_nonneg_left (by positivity) (by positivity) (Nat.cast_le.mpr hu.le)))

end BPSW.CleanPrice

#check @BPSW.CleanPrice.low_price
#check @BPSW.CleanPrice.price
#print axioms BPSW.CleanPrice.low_price
#print axioms BPSW.CleanPrice.price
