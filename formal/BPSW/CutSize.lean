import BPSW.WordRange
import BPSW.MasterDraw
import BPSW.MasterPlacement

set_option Elab.async false

open scoped BigOperators Classical
open BPSW.MasterCrt BPSW.TestSpectrum BPSW.WordRange

namespace BPSW.CutSize

variable {ι β : Type*} [Fintype ι] {M : Finset β} {d : ℕ}
    {l : Labels M} {P : Population ι l d} {a : Finset β}

/-- Unit classes at each retained prime are bounded by the population scale. -/
theorem unit_card (c : Cut P a) (i : c.T) : Nat.card (ZMod i.val)ˣ ≤ P.X := by
  letI : NeZero i.val := ⟨(c.hT _ i.property).ne_zero⟩
  rw [Nat.card_eq_fintype_card]
  exact (RoughSize.unit_card i.val).trans (P.hs _ (WordLabels.high_subset l a (c.subT i.property))).2

/-- A bound on the number of retained primes gives the required product
bound for all local character group sizes. -/
theorem char_prod (c : Cut P a) {N : ℕ} (hsize : c.T.card ≤ P.k)
    (hcap : P.X ^ P.k ≤ 2 ^ N) :
    (∏ i : c.T, Nat.card (AddChar (Additive (ZMod i.val)ˣ) ℂ)) ≤ 2 ^ N := by
  calc
    _ ≤ ∏ _i : c.T, P.X := by
      apply Finset.prod_le_prod'
      intro i _
      letI : NeZero i.val := ⟨(c.hT _ i.property).ne_zero⟩
      change Nat.card (MasterRecord.Ch i.val) ≤ P.X
      rw [Nat.card_eq_fintype_card]
      exact (MasterDraw.char_bound i.val).trans
        (P.hs _ (WordLabels.high_subset l a (c.subT i.property))).2
    _ = P.X ^ c.T.card := by simp
    _ ≤ _ := (Nat.pow_le_pow_right (zero_lt_one.trans P.hX) hsize).trans hcap

/-- If all coordinates of the cut lie in S, the excluded-coordinate set
is empty and the placement threshold follows from the uniform one. -/
theorem threshold (c : Cut P a) {t l' H : ℕ} (ht : 0 < t) (hsize : c.T.card ≤ P.k)
    (hcap : t ^ P.k * P.X ^ (l' - 1) ≤ H) (S : Finset ℕ) (hTS : c.T ⊆ S) :
    t ^ Fintype.card ↥c.T * P.X ^ (l' + (MasterPlacement.excluded S c.T).card - 1) ≤ H := by
  have hEmpty : MasterPlacement.excluded S c.T = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i hi
    exact (Finset.mem_filter.mp hi).2 (hTS i.property)
  rw [hEmpty, Finset.card_empty, Nat.add_zero, Fintype.card_coe]
  exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right ht hsize)).trans hcap

/-- The arithmetic representatives agree with the prime values after
passing from population indices to the cut's image. -/
theorem rep (c : Cut P a) : ∀ i ∈ c.C.image P.b, (c.y i : ZMod (modulus c.T)) = i := by
  intro i hi
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
  exact c.hy j hj

end BPSW.CutSize

#check @BPSW.CutSize.unit_card
#check @BPSW.CutSize.char_prod
#check @BPSW.CutSize.threshold
#check @BPSW.CutSize.rep
#print axioms BPSW.CutSize.unit_card
#print axioms BPSW.CutSize.char_prod
#print axioms BPSW.CutSize.threshold
#print axioms BPSW.CutSize.rep
