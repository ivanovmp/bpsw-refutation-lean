import BPSW.MasterCrt
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Order.Interval.Finset.Nat

set_option Elab.async false
open scoped BigOperators Classical
open BPSW.MasterCrt

namespace BPSW.PoolPrefix

/-- Bounded products of prime supports give a family of the prescribed
size on which the entire support is constant. -/
theorem common {W : Finset ℕ} {R t : ℕ} (w : ℕ → Finset ℕ)
    (hw : ∀ i ∈ W, MasterCrt.Primes (w i)) (hr : ∀ i ∈ W, MasterCrt.modulus (w i) ≤ R)
    (ht : 0 < t) (hR : 0 < R) (hn : t*R ≤ W.card) :
    ∃ F ⊆ W, F.card = t ∧ ∃ i ∈ F, ∀ j ∈ F, w j = w i := by
  let f (i : ℕ) := modulus (w i)
  let A := Finset.Icc 1 R
  have hMaps (i : ℕ) (hi : i ∈ W) : f i ∈ A :=
    Finset.mem_Icc.mpr ⟨Finset.prod_pos fun p hp => (hw i hi p hp).pos, hr i hi⟩
  have hA : A.Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hR⟩⟩
  have hSize : A.card * t ≤ W.card := by
    simpa [A, mul_comm] using hn
  obtain ⟨q,_,hq⟩ := Finset.exists_le_card_fiber_of_mul_le_card_of_maps_to hMaps hA hSize
  obtain ⟨F,hF,hCard⟩ := Finset.exists_subset_card_eq hq
  have hSub : F ⊆ W := hF.trans (Finset.filter_subset _ _)
  have hNonempty : F.Nonempty := Finset.card_pos.mp (hCard.symm ▸ ht)
  obtain ⟨i,hi⟩ := hNonempty
  have hiEq := (Finset.mem_filter.mp (hF hi)).2
  refine ⟨F,hSub,hCard,i,hi,?_⟩
  intro j hj
  have hjEq := (Finset.mem_filter.mp (hF hj)).2
  have he := congrArg Nat.primeFactors (hjEq.trans hiEq.symm)
  exact (Nat.primeFactors_prod (hw j (hSub hj))).symm.trans
    (he.trans (Nat.primeFactors_prod (hw i (hSub hi))))

end BPSW.PoolPrefix

#check @BPSW.PoolPrefix.common
#print axioms BPSW.PoolPrefix.common
