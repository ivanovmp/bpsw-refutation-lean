import BPSW.PoolMangoldt
import BPSW.PoolTransfer

set_option Elab.async false
set_option maxHeartbeats 650000
open scoped BigOperators Classical
open ArithmeticFunction BPSW.PoolMangoldt BPSW.HitPool

namespace BPSW.PoolCarrier

variable {X : ℕ} {I S : Finset ℕ} {w : ℕ → Finset ℕ} {A : ℝ}

def progression (S : Finset ℕ) (m : ℕ) := S.filter fun r => m ∣ r-1

theorem rearrange (hs : ∀ i ∈ I, w i ⊆ S) (m : ℕ) :
    PoolMangoldt.count I w m = ∑ r ∈ progression S m, (links I w r:ℝ) := by
  let f (i r : ℕ) : ℝ := if r ∈ w i then 1 else 0
  have he (i) (hi : i ∈ I) : (∑ r ∈ w i, if m ∣ r-1 then (1:ℝ) else 0) =
      ∑ r ∈ progression S m, f i r := by
    have hh : (w i).filter (fun r => m ∣ r-1) =
        (progression S m).filter (fun r => r ∈ w i) := by
      ext r
      simp only [progression,Finset.mem_filter]
      exact ⟨fun h => ⟨⟨hs i hi h.1,h.2⟩,h.1⟩,fun h => ⟨h.2,h.1.2⟩⟩
    unfold f
    rw [← Finset.sum_filter,← Finset.sum_filter,hh]
  unfold PoolMangoldt.count
  rw [Finset.sum_congr rfl he,Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hh : I.filter (fun i => r ∈ w i) = HitSpread.fibre w I r := by
    ext i
    simp only [HitSpread.fibre,Finset.mem_filter]
  unfold f links
  rw [← Finset.sum_filter,hh,Finset.sum_const,nsmul_eq_mul,mul_one]

theorem upper (hs : ∀ i ∈ I, w i ⊆ S)
    (hr : ∀ r ∈ S, (links I w r:ℝ) ≤ A * (1/(r:ℝ))) (m : ℕ) :
    PoolMangoldt.count I w m ≤ A * ∑ r ∈ progression S m, 1/(r:ℝ) := by
  rw [rearrange hs,Finset.mul_sum]
  exact Finset.sum_le_sum fun r h => hr r (Finset.mem_filter.mp h).1

noncomputable def price (X : ℕ) (S : Finset ℕ) :=
  ∑ m ∈ Finset.Icc 1 X, vonMangoldt m * (∑ r ∈ progression S m, 1/(r:ℝ))^2

theorem bound (hs : ∀ i ∈ I, w i ⊆ S) (hx : ∀ r ∈ S, 1 < r ∧ r ≤ X)
    (hr : ∀ r ∈ S, (links I w r:ℝ) ≤ A * (1/(r:ℝ))) :
    PoolCoins.energy I w ≤ A^2 * price X S := by
  rw [PoolMangoldt.energy (fun i hi r h => hx r (hs i hi h)),price,Finset.mul_sum]
  refine Finset.sum_le_sum fun m _ => ?_
  have hpos : 0 ≤ PoolMangoldt.count I w m := by
    rw [rearrange hs]
    exact Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  rw [mul_left_comm (A^2),← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hpos (upper hs hr m) 2)
    vonMangoldt_nonneg

end BPSW.PoolCarrier

#check @BPSW.PoolCarrier.rearrange
#check @BPSW.PoolCarrier.upper
#check @BPSW.PoolCarrier.bound
#print axioms BPSW.PoolCarrier.rearrange
#print axioms BPSW.PoolCarrier.upper
#print axioms BPSW.PoolCarrier.bound
