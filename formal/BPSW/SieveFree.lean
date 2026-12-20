import BPSW.SieveRadical

set_option Elab.async false
set_option maxHeartbeats 600000
open scoped BigOperators Classical
open BPSW.MasterCrt BPSW.SieveScreen BPSW.SieveLoss BPSW.SieveLower
open BPSW.SieveMain BPSW.ShortJoin BPSW.ShortPair

namespace BPSW.SieveFree

variable {Q W U R : Finset ℕ} {d P z : ℕ}

theorem pos (hp : Primes W) : 0 ≤ g W := by
  refine Finset.prod_nonneg fun p h => ?_
  have hh : (1:ℝ) < p := by exact_mod_cast (hp p h).one_lt
  exact div_nonneg (by norm_num) (sub_nonneg.mpr hh.le)

theorem mass (hd : SievePaid.small ∣ d) (P : ℕ) (Q : Finset ℕ) (hz : 1 < z) :
    (∑ W ∈ (primes d P z Q).powerset, g W) ≤ factor z := by
  let S := primes d P z Q
  have hc := (by decide : 12 ∣ SievePaid.small).trans hd
  have h := main hd P Q hz
  have hm : 0 < model S density :=
    pos_of_mul_pos_right (lt_of_lt_of_le zero_lt_one h) (factor_pos hz).le
  apply le_of_mul_le_mul_right _ hm
  refine le_trans ?_ h
  unfold g
  rw [← Finset.prod_one_add,model,← Finset.prod_mul_distrib]
  apply Finset.prod_le_one
  · intro p hp
    obtain ⟨hl,hh,_⟩ := local_bounds hc hp
    exact mul_nonneg (by linarith) (by linarith)
  · intro p _
    nlinarith [sq_nonneg (density p)]

theorem peel (A : Family) (hu : Primes U) (hr : Primes R)
    (hs : inside A U) (hh : ∀ W ∈ A, R ⊆ W) :
    (∑ W ∈ A, g W) ≤ g R * ∑ W ∈ U.powerset, g W := by
  let f (W : Finset ℕ) := W \ R
  have he (W) (hw : W ∈ A) : f W ∪ R = W := Finset.sdiff_union_of_subset (hh W hw)
  have hi : Set.InjOn f ↑A := by
    intro W hw X hx h
    exact (he W hw).symm.trans ((congrArg (· ∪ R) h).trans (he X hx))
  have hm : A.image f ⊆ U.powerset := by
    intro V h
    obtain ⟨W,hw,rfl⟩ := Finset.mem_image.mp h
    exact Finset.mem_powerset.mpr (Finset.sdiff_subset.trans (hs W hw))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum_of_subset_of_nonneg (f := g) hm
      (fun W h _ => pos fun p hp => hu p (Finset.mem_powerset.mp h hp))) (pos hr))
  rw [Finset.sum_image hi,Finset.mul_sum]
  refine le_of_eq (Finset.sum_congr rfl fun W hw => ?_)
  rw [mul_comm, g,g,g,← Finset.prod_union (show Disjoint (f W) R from Finset.sdiff_disjoint),he W hw]

end BPSW.SieveFree

#check @BPSW.SieveFree.pos
#check @BPSW.SieveFree.mass
#check @BPSW.SieveFree.peel
#print axioms BPSW.SieveFree.pos
#print axioms BPSW.SieveFree.mass
#print axioms BPSW.SieveFree.peel
