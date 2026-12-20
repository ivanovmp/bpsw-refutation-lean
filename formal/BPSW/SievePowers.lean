import Mathlib.Algebra.IsPrimePow
import Mathlib.Data.Nat.Sqrt
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Prod

set_option Elab.async false
open scoped Classical

namespace BPSW.SievePowers

/-- Count proper prime powers by the possible bases and exponents. -/
theorem count {a b Y k : ℕ} (hb : b ≤ Y) (hk : Y ≤ 2^k) :
    ((Finset.Ioc a b).filter (fun n => IsPrimePow n ∧ ¬ n.Prime)).card ≤ Nat.sqrt Y * k := by
  let S := (Finset.Ioc 0 (Nat.sqrt Y)) ×ˢ (Finset.Ioc 0 k)
  let power (x : ℕ × ℕ) := x.1 ^ x.2
  have hsub : ((Finset.Ioc a b).filter fun n => IsPrimePow n ∧ ¬ n.Prime) ⊆ S.image power := by
    intro n hn
    obtain ⟨hnI, hnp, hnPrime⟩ := Finset.mem_filter.mp hn
    obtain ⟨p, j, hp, hj, he⟩ := (isPrimePow_nat_iff n).mp hnp
    have hj2 : 2 ≤ j := by
      by_contra! h
      have hj1 : j = 1 := by omega
      apply hnPrime
      rwa [← he, hj1, pow_one]
    have hbound : p ^ j ≤ Y := he ▸ ((Finset.mem_Ioc.mp hnI).2.trans hb)
    have hbase : p ≤ Nat.sqrt Y :=
      Nat.le_sqrt'.mpr ((Nat.pow_le_pow_right hp.one_lt.le hj2).trans hbound)
    have hexp : j ≤ k := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
      ((Nat.pow_le_pow_left hp.two_le j).trans (hbound.trans hk))
    exact Finset.mem_image.mpr ⟨(p,j),
      Finset.mem_product.mpr ⟨Finset.mem_Ioc.mpr ⟨hp.pos,hbase⟩,
        Finset.mem_Ioc.mpr ⟨hj,hexp⟩⟩, he⟩
  refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans ?_)
  simp [S, Finset.card_product]

end BPSW.SievePowers

#check @BPSW.SievePowers.count
#print axioms BPSW.SievePowers.count
