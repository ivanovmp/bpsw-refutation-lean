import BPSW.MinorEnds
import BPSW.MinorBoth

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000
open scoped BigOperators Classical


namespace BPSW.MinorIdentity


open BPSW.MinorVertex BPSW.MinorArray BPSW.MinorCount BPSW.MinorFlat BPSW.TagChoice
open BPSW.MinorFill BPSW.MinorPad BPSW.MinorCell BPSW.BandFamily BPSW.PairTags
open scoped ComplexConjugate
variable {J b N k v y i m U Y L V : ℕ} {I S T A : Finset ℕ} {P : ℕ → Finset ℕ}
  {D B : ℕ → ℝ} {F : Tests I P (m+1)} {r : ℕ → Tags I P}
open BPSW.MinorGraph

open BPSW.MinorVector BPSW.MinorAction BPSW.MinorEnds BPSW.MinorFactor
theorem identity (h : Box b N k v y L V S T D B) (hf : Family J b I P)
    (hg : 244 ≤ BandGrid.g J b) (hb : 1 ≤ b) (hv : m * MinorBand.R J b I ≤ v)
    (hr : ∀ a ∈ tags I P y, product (r a) = a) (F : Tests I P (m+1)) (i : ℕ) :
    MinorLayer.sum b (2^y) (tags I P y) (MinorMask.coeff S T D B (MinorPieces.piece F r i)) =
      (fee I P i:ℂ)*form (vertices I P (m+1) (2^i*2^y*L) L V) (MinorFactor.mass I P (m+1))
        (vec S T D B) (act (vertices I P (m+1) (2^i*2^y*L) L V)
          (K F r b (2^y) i (tags I P y) (Finset.Ioc L (2*L)) (Finset.Ioc V (2*V))) (vec S T D B)) := by
  rw [flat,K,MinorPush.expand,Finset.mul_sum]
  have hs := MinorFactor.subset h F r (tags I P y) (2^y) i
  refine Eq.trans ?_ (Finset.sum_subset hs ?_)
  · refine Finset.sum_congr rfl fun e he => ?_
    have heq := MinorFactor.combine hf e i (2^y) _ _ (inside D B he)
    split
    · exact heq.symm
    next hn =>
      have hw : wt D B e.2.1 = 0 := by
        by_contra hh
        exact hn (MinorBoth.both h hf hg hb hv hr he hh)
      simp [hw]
  intro e he hn
  rcases outside D B he hn with hl | hr'
  · simp [hl]
  simp [hr']

end BPSW.MinorIdentity

#check @BPSW.MinorIdentity.identity
#print axioms BPSW.MinorIdentity.identity
