import BPSW.TagChoice
import BPSW.BandEligible

set_option Elab.async false
set_option maxHeartbeats 650000

open scoped BigOperators
open BPSW.BoxDyadic BPSW.BandGrid BPSW.BandFamily BPSW.TagChoice

namespace BPSW.TagSize

theorem bound {s m K : ℕ} {I : Finset ℕ} {P : ℕ → Finset ℕ}
    (hb : 0 < bits s m) (hg : K + 3 ≤ g K (bits s m))
    (h : Family K (bits s m) I P) (f : Tags I P) :
    8 * product f ≤ SlotCut.W s m := by
  let b := bits s m
  let U := hi K b K
  have hU (i : ℕ) (hiI : i ∈ I) : hi K b i ≤ U := by
    have hiK := Nat.le_of_lt_succ (Finset.mem_range.mp (h.small hiI))
    change (2:ℕ)^(a K b i + g K b) ≤ 2^(a K b K + g K b)
    apply Nat.pow_le_pow_right (by decide)
    have hmul := Nat.mul_le_mul_right (g K b) (show 2*i+1 ≤ 2*K+1 by omega)
    unfold a
    omega
  have htag (i : ℕ) (hiI : i ∈ I) : extend f i ≤ (2:ℕ)^U := by
    have hp := h.band i hiI (extend_mem f i hiI)
    have he := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2
    exact he.trans (Nat.pow_le_pow_right (by decide) (hU i hiI))
  have hprod : product f ≤ (2:ℕ)^(K*U) := calc
    _ = ∏ i ∈ I, extend f i := (extend_prod f).symm
    _ ≤ ∏ _i ∈ I, (2:ℕ)^U := Finset.prod_le_prod' htag
    _ = _ := by rw [Finset.prod_const, h.card, ← pow_mul, mul_comm U K]
  have hindex : 3 + K*U ≤ SlotCut.index s m :=
    (SlotCut.root s m _).mpr (BandSize.upper hb hg (le_refl K))
  calc
    _ ≤ 8 * (2:ℕ)^(K*U) := Nat.mul_le_mul_left _ hprod
    _ = (2:ℕ)^(3+K*U) := by rw [pow_add, show (2:ℕ)^3 = 8 by decide]
    _ ≤ SlotCut.W s m := Nat.pow_le_pow_right (by decide) hindex

end BPSW.TagSize

#check @BPSW.TagSize.bound
#print axioms BPSW.TagSize.bound
