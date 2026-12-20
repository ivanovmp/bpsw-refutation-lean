import BPSW.TagRemoval

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical
open Filter BPSW.MasterCrt

namespace BPSW.TagExpand


open BPSW.TagChoice BPSW.TagRemoval BPSW.MarkPoint BPSW.MarkLoss

variable {I : Finset ℕ} {P : ℕ → Finset ℕ}

theorem formula (hp : ∀ i ∈ I, Primes (P i)) (hd : Set.PairwiseDisjoint (I : Set ℕ) P)
    (z : ℕ) :
    Z I P z = ∑ f : Tags I P, if product f ∣ z then 1 / L I P (z / product f) else 0 := by
  have he (S : Finset ℕ) : localZ S z = ∑ p : ↥S, piece S z p.val := by
    rw [localZ,marks,Finset.sum_filter]
    exact (Finset.sum_attach S (piece S z)).symm
  rw [Z,← Finset.prod_attach]
  simp only [he]
  refine (Fintype.prod_sum (κ := fun i : ↥I => ↥(P i)) (fun i p => piece (P i) z p.val)).trans ?_
  exact Finset.sum_congr rfl fun f _ => term_eq hp hd f z

end BPSW.TagExpand

#check @BPSW.TagExpand.formula
#print axioms BPSW.TagExpand.formula
