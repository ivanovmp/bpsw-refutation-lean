import BPSW.ShortTail

set_option Elab.async false
set_option maxHeartbeats 500000
open scoped BigOperators Classical
open Real BPSW.ShortBlock BPSW.ShortPair BPSW.ShortTail BPSW.ShortJoin BPSW.MasterCrt

namespace BPSW.ShortLocal

variable {S : Finset ℕ} {z r : ℕ} {g : ℕ → ℝ}

private theorem cap (hz : 1 ≤ z) (hs : ∀ i ∈ S, i ≤ z)
    {A : Finset ℕ} (ht : A ⊆ S) (hr : A.card ≤ r) : modulus A ≤ z ^ r := by
  calc
    _ ≤ ∏ _i ∈ A, z := Finset.prod_le_prod' fun i hi => hs i (ht hi)
    _ = z^A.card := Finset.prod_const _
    _ ≤ _ := Nat.pow_le_pow_right hz hr

def block (hz : 1 ≤ z) (hs : ∀ i ∈ S, i ≤ z) (r : ℕ) : Pack S (z^r) z where
  U := terms S r
  B := S.powersetCard (r+1)
  iu := fun _ h => Finset.mem_powerset.mp (Finset.mem_filter.mp h).1
  ib := fun _ h => (Finset.mem_powersetCard.mp h).1
  dis := by
    refine Finset.disjoint_left.mpr fun i hi hj => ?_
    have h := (Finset.mem_filter.mp hi).2
    have hh := (Finset.mem_powersetCard.mp hj).2
    omega
  lu := fun _ h => cap hz hs (Finset.mem_powerset.mp (Finset.mem_filter.mp h).1)
    (Finset.mem_filter.mp h).2
  lb := by
    rw [← pow_succ]
    exact fun _ h => cap hz hs (Finset.mem_powersetCard.mp h).1
      (Finset.mem_powersetCard.mp h).2.le

variable (hz : 1 ≤ z) (hs : ∀ i ∈ S, i ≤ z)

theorem tail (hr : Even r) (g : ℕ → ℝ) :
    -eval (block hz hs r).B g = extra S g r := by
  have ho : Odd (r+1) := Nat.odd_add_one.mpr (Nat.not_odd_iff_even.mpr hr)
  change -(∑ W ∈ S.powersetCard (r+1), ∏ i ∈ W, -g i) = _
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun W hW => ?_
  rw [Finset.prod_neg, (Finset.mem_powersetCard.mp hW).2, ho.neg_one_pow,neg_one_mul,neg_neg]

theorem sandwich (hr : Even r) (hg : ∀ i ∈ S, 0 ≤ g i ∧ g i ≤ 1) :
    Sandwich (block hz hs r) g := by
  have hh := ShortBlock.bounds S g r hg hr
  refine ⟨Finset.prod_nonneg (fun i hi => sub_nonneg.mpr (hg i hi).2),hh.1,?_⟩
  rw [tail hz hs hr,sub_le_iff_le_add,add_comm]
  exact hh.2

theorem error (hr : Even r) (hg : ∀ i ∈ S, 0 ≤ g i ∧ g i ≤ 1/2)
    (hu : (∑ i ∈ S, g i) ≤ 36) :
    Error (block hz hs r) g (fee (r+1)) := by
  unfold Error
  rw [tail hz hs hr]
  have hb := sandwich hz hs hr (fun i hi => ⟨(hg i hi).1,(hg i hi).2.trans (by norm_num)⟩)
  exact (ShortTail.error r hg hu).trans (mul_le_mul_of_nonneg_left hb.hi (by unfold fee; positivity))

end BPSW.ShortLocal

#check @BPSW.ShortLocal.tail
#check @BPSW.ShortLocal.sandwich
#check @BPSW.ShortLocal.error
#print axioms BPSW.ShortLocal.tail
#print axioms BPSW.ShortLocal.sandwich
#print axioms BPSW.ShortLocal.error
