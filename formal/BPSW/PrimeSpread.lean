import BPSW.PrimeDraw
import BPSW.PrimeWidth

set_option Elab.async false
set_option maxHeartbeats 650000
open scoped BigOperators Classical
open BPSW.MasterCrt BPSW.PrimeInput BPSW.PrimeDraw

namespace BPSW.PrimeSpread

variable {X T Z R k W i : ℕ} (u : Supply X T Z R)
include u

theorem upper (hi : i ∈ u.I) :
    modulus (plus Z i ∪ minus Z i) ≤ X^2 := by
  have hh := (u.signs i hi).1
  have hx := (u.interval i hi).1
  have hdiv {F : Finset ℕ} {n : ℕ} (h : F ⊆ n.primeFactors) (hn : 0 < n) :
      modulus F ≤ n := Nat.le_of_dvd hn
    ((Finset.prod_dvd_prod_of_subset _ _ _ h).trans (Nat.prod_primeFactors_dvd n))
  rw [modulus,Finset.prod_union (apart (by omega : 1 < i) Z).symm,sq]
  exact Nat.mul_le_mul ((hdiv (n := i+1) Finset.inter_subset_left (by omega)).trans hx)
    ((hdiv (n := i-1) Finset.inter_subset_left (by omega)).trans (by omega))

theorem width (hk : 0 < k) (hw : (2^k)^(2^k)*X^2 ≤ W^k) (hi : i ∈ u.I) :
    2^(plus Z i ∪ minus Z i).card ≤ W := by
  have hp : Primes (plus Z i ∪ minus Z i) := by
    intro r hr
    rcases Finset.mem_union.mp hr with h|h <;>
      exact (mem_low.mp (Finset.mem_inter.mp h).2).1
  exact (Nat.pow_le_pow_iff_left hk.ne').mp ((PrimeWidth.bound k hp).trans
    ((Nat.mul_le_mul_left _ (upper u hi)).trans hw))

noncomputable def marginal (u : Supply X T Z R)
    (hk : 0 < k) (hw : (2^k)^(2^k)*X^2 ≤ W^k) {ρ : ℝ} (hp : 0 < ρ)
    (hl : ∀ i ∈ u.I, ρ * W * modulus (medium T Z i) ≤ (T:ℝ)^(medium T Z i).card) :
    Marginal u where
  ρ := ρ
  pos := hp
  lower := by
    intro i hi
    have hh := Nat.pow_le_pow_right (by decide : 0 < 2)
      (Finset.card_filter_le (plus Z i ∪ minus Z i) (fun r => r ≤ T))
    refine le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left ?_ hp.le) (Nat.cast_nonneg _)) (hl i hi)
    exact_mod_cast hh.trans (width u hk hw hi)

end BPSW.PrimeSpread

#check @BPSW.PrimeSpread.upper
#check @BPSW.PrimeSpread.width
#check @BPSW.PrimeSpread.marginal
#print axioms BPSW.PrimeSpread.upper
#print axioms BPSW.PrimeSpread.width
#print axioms BPSW.PrimeSpread.marginal
