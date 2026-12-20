import BPSW.MarkCostOne
import BPSW.MarkPoint

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical
open Filter BPSW.MasterCrt BPSW.ShortCount

namespace BPSW.MarkLoss


open BPSW.MarkPoint BPSW.MarkAvoid

variable {I S : Finset ℕ} {P : ℕ → Finset ℕ} {u v z : ℕ}

noncomputable def Z (I : Finset ℕ) (P : ℕ → Finset ℕ) (z : ℕ) :=
  ∏ i ∈ I, localZ (P i) z

theorem factor (hp : ∀ i ∈ I, Primes (P i)) : 0 ≤ Z I P z ∧ Z I P z ≤ 1 :=
  ⟨Finset.prod_nonneg (fun i hi => (MarkPoint.bound (hp i hi)).1),
    Finset.prod_le_one (fun i hi => (MarkPoint.bound (hp i hi)).1)
      (fun i hi => (MarkPoint.bound (hp i hi)).2)⟩

theorem loss (hp : ∀ i ∈ I, Primes (P i)) (hs : ∀ i ∈ I, P i ⊆ S)
    (huv : 1 ≤ u*v) :
    1 - Z I P (u*v-1) ≤ (∑ i ∈ I, if miss (P i) u v then (1:ℝ) else 0) +
      (∑ p ∈ S, if u*v ≡ 1 [MOD p^2] then (1:ℝ) else 0) := by
  let L (i : ℕ) := if miss (P i) u v then (1:ℝ) else 0
  let R (p : ℕ) := if u*v ≡ 1 [MOD p^2] then (1:ℝ) else 0
  have hl (i : ℕ) : 0 ≤ L i := by unfold L; split <;> norm_num
  have hr (p : ℕ) : 0 ≤ R p := by unfold R; split <;> norm_num
  have h0 := Finset.sum_nonneg (s := I) fun i _ => hl i
  have h1 := Finset.sum_nonneg (s := S) fun p _ => hr p
  have h2 := sub_le_self (1:ℝ) (factor (z := u*v-1) hp).1
  by_cases hm : ∃ i ∈ I, miss (P i) u v
  · obtain ⟨i,hi,he⟩ := hm
    have hh := Finset.single_le_sum (f := L) (fun i _ => hl i) hi
    rw [show L i = 1 from if_pos he] at hh
    exact h2.trans (hh.trans (le_add_of_nonneg_right h1))

  by_cases hd : ∃ p ∈ S, u*v ≡ 1 [MOD p^2]
  · obtain ⟨p,hp',he⟩ := hd
    have hh := Finset.single_le_sum (f := R) (fun i _ => hr i) hp'
    rw [show R p = 1 from if_pos he] at hh
    exact h2.trans (hh.trans (le_add_of_nonneg_left h0))
  have hz : Z I P (u*v-1) = 1 := by
    refine Finset.prod_eq_one fun i hi => MarkPoint.eq_one (hp i hi) ?_ ?_
    · by_contra hn
      refine hm ⟨i,hi,fun p h he => hn ⟨p,?_⟩⟩
      exact Finset.mem_filter.mpr ⟨h,(Nat.modEq_iff_dvd' huv).mp he.symm⟩
    · exact fun p h he => hd ⟨p,hs i hi h,((Nat.modEq_iff_dvd' huv).mpr he).symm⟩
  rw [hz,sub_self]
  exact add_nonneg h0 h1

end BPSW.MarkLoss

#check @BPSW.MarkLoss.factor
#check @BPSW.MarkLoss.loss
#print axioms BPSW.MarkLoss.factor
#print axioms BPSW.MarkLoss.loss
