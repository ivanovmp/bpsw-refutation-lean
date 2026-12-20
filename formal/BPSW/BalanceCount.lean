import BPSW.PrimeSift

set_option Elab.async false
set_option maxHeartbeats 850000

open scoped BigOperators Classical
open BPSW.ShortJoin BPSW.ShortPair BPSW.ShortCount BPSW.PrimeModel

namespace BPSW.BalanceCount

theorem interval {w D u v : ℕ} (F : Family) (hi : inside F (PrimeMask.mask 1 w))
    (hl : level F D) (huv : u ≤ v) :
    |(∑ n ∈ Finset.Ioc u v, eval F (test Nat.primeFactors n)) -
      ((v : ℝ)-u) * eval F inv| ≤ D := by
  let a : Pack (PrimeMask.mask 1 w) D w :=
    ⟨F, ∅, hi, by simp [inside], by simp, hl, by simp [level]⟩
  have he := PrimeSift.error 0 a huv (by decide : 0 < (1 : ℕ))
  have hbase : PrimeSift.base u v 1 0 = Finset.Ioc u v := by
    ext n
    simp [PrimeSift.base, Nat.ModEq, Nat.mod_one]
  simp only [hbase, PrimeSift.scale, Nat.cast_one, div_one] at he
  have h := (ShortCount.discrepancy F (price (Finset.Ioc u v) (fun _ => 1) Nat.primeFactors)
    inv ((v : ℝ)-u)).trans he
  simpa only [ShortCount.expand, one_mul] using h

theorem upto {w D : ℕ} (F : Family) (hi : inside F (PrimeMask.mask 1 w))
    (hl : level F D) (L : ℕ) :
    |(∑ n ∈ Finset.Icc 1 L, eval F (test Nat.primeFactors n)) - (L : ℝ) * eval F inv| ≤ D := by
  have h : Finset.Ioc 0 L = Finset.Icc 1 L := by
    ext n
    simp only [Finset.mem_Ioc, Finset.mem_Icc]
    omega
  simpa only [h, Nat.cast_zero, sub_zero] using interval F hi hl (Nat.zero_le L)

end BPSW.BalanceCount

#check @BPSW.BalanceCount.interval
#check @BPSW.BalanceCount.upto
#print axioms BPSW.BalanceCount.interval
#print axioms BPSW.BalanceCount.upto
