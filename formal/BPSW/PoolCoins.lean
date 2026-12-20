import BPSW.PoolCosts
import BPSW.PoolBilinear
import BPSW.PoolHarmonic
import BPSW.HitCharge

set_option Elab.async false
set_option maxHeartbeats 650000
open scoped BigOperators Classical
open BPSW.HitPool BPSW.PoolCosts

namespace BPSW.PoolCoins

variable {ι : Type*}

noncomputable def main (I : Finset ι) (w : ι → Finset ℕ) (a : ℝ) (r : ℕ) :=
  (a / I.card) * links I w r

noncomputable def extra (a h : ℝ) (r : ℕ) := (a/h^2)/(r:ℝ)

noncomputable def coin (I : Finset ι) (w : ι → Finset ℕ) (a h : ℝ) (r : ℕ) :=
  main I w a r + extra a h r

noncomputable def energy (I : Finset ι) (w : ι → Finset ℕ) :=
  ∑ i ∈ I, ∑ j ∈ I, ∑ r ∈ w i, ∑ s ∈ w j, kernel r s

variable {I : Finset ι} {w : ι → Finset ℕ} {S : Finset ℕ} {a h C : ℝ} {D X : ℕ}

theorem mass (ha : 0 ≤ a) (hn : 0 < I.card) (hw : ∀ i ∈ I, (w i).card ≤ D)
    (S : Finset ℕ) : (∑ r ∈ S, main I w a r) ≤ a*D := by
  unfold main
  rw [← Finset.mul_sum,← Nat.cast_sum]
  refine (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (HitCharge.links_sum S I w hw))
    (by positivity : 0 ≤ a / I.card)).trans_eq ?_
  rw [Nat.cast_mul,← mul_assoc,div_mul_cancel₀ _ (by positivity)]

theorem price (hn : 0 < I.card) (hs : ∀ i ∈ I, w i ⊆ S)
    (hc : energy I w ≤ C*(I.card:ℝ)^2) (a : ℝ) :
    total S (main I w a) (main I w a) ≤ C*a^2 := by
  calc
    _ = (a/I.card)^2 * energy I w := by
      unfold energy total main
      rw [← PoolBilinear.swap I S w kernel hs,Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun s _ => by ring
    _ ≤ (a/I.card)^2 * (C*(I.card:ℝ)^2) := mul_le_mul_of_nonneg_left hc (sq_nonneg _)
    _ = _ := by field_simp

theorem bounds (hx : 0 < X) (hs : ∀ r ∈ S, 1 < r ∧ r ≤ X)
    (hh : 1+Real.log X ≤ h) (ha : 0 ≤ a)
    (hn : 0 < I.card) (hw : ∀ i ∈ I, (w i).card ≤ D)
    (hu : ∀ i ∈ I, w i ⊆ S) (hc : energy I w ≤ C*(I.card:ℝ)^2) :
    (∑ r ∈ S, coin I w a h r) ≤ a*(D+1:ℝ) ∧
    PairMoment.cost S (coin I w a h) ≤ (C+2*D+1)*a^2 := by
  have hh' : 1 ≤ h := le_trans
    (le_add_of_nonneg_right (Real.log_nonneg (by exact_mod_cast hx))) hh
  have hl := mass ha hn hw S
  have hr : (∑ r ∈ S, extra a h r) ≤ a/h :=
    PoolHarmonic.bound hx (fun r hr => ⟨(hs r hr).1.le,(hs r hr).2⟩) ha hh
  constructor
  · unfold coin
    rw [Finset.sum_add_distrib,mul_add,mul_one]
    exact add_le_add hl (hr.trans (div_le_self ha hh'))
  · exact PoolCosts.bound hs hh hh' (fun r _ => by unfold main; positivity)
      (fun r _ => by unfold extra; positivity) ha (Nat.cast_nonneg D) hl hr (price hn hu hc a)

end BPSW.PoolCoins

#check @BPSW.PoolCoins.mass
#check @BPSW.PoolCoins.price
#check @BPSW.PoolCoins.bounds
#print axioms BPSW.PoolCoins.mass
#print axioms BPSW.PoolCoins.price
#print axioms BPSW.PoolCoins.bounds
