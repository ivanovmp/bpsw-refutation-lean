import BPSW.WordDraw

set_option Elab.async false

open scoped BigOperators Classical
open BPSW.PrimitiveCrt BPSW.TestSpectrum BPSW.WordLabels

namespace BPSW.WordCut

/-- A product of local orders below L^(m+1) permits at most m coordinates
with order greater than L. -/
theorem card_large (I : Finset ℕ) (z : Word) {L m : ℕ} (hL : 0 < L)
    (hprod : (∏ p ∈ I, orderOf (z p)) < L ^ (m + 1)) :
    (I.filter fun p => L < orderOf (z p)).card ≤ m := by
  let T := I.filter fun p => L < orderOf (z p)
  have hLower : L ^ T.card ≤ ∏ p ∈ T, orderOf (z p) := by
    rw [← Finset.prod_const]
    apply Finset.prod_le_prod'
    intro p hp
    exact (Finset.mem_filter.mp hp).2.le
  have hUpper : (∏ p ∈ T, orderOf (z p)) ≤ ∏ p ∈ I, orderOf (z p) :=
    Finset.prod_le_prod_of_subset_of_one_le' (Finset.filter_subset _ _)
      (fun p _ _ => orderOf_pos (z p))
  by_contra! hTooMany
  exact (not_le_of_gt hprod)
    ((Nat.pow_le_pow_right hL (Nat.succ_le_of_lt hTooMany)).trans (hLower.trans hUpper))

variable {ι β : Type*} {M : Finset β}

/-- If there are at most m large-order coordinates, removing their
incidences from B deletes at most mD records. -/
theorem card_low (l : Labels M) (a : Finset β) (z : Word) (B : Finset ι)
    (labels : ι → Finset β) {L m D : ℕ}
    (hsub : ∀ i ∈ B, labels i ⊆ a)
    (hdeg : ∀ r ∈ a, (B.filter fun i => r ∈ labels i).card ≤ D)
    (hLarge : ((high l a).filter fun p => L < orderOf (z p)).card ≤ m) :
    B.card ≤ (B.filter fun i => ∀ p ∈ high l (labels i), orderOf (z p) ≤ L).card +
      m * D := by
  let T := (high l a).filter fun p => L < orderOf (z p)
  let low (i : ι) := ∀ p ∈ high l (labels i), orderOf (z p) ≤ L
  let hit (p : ℕ) := B.filter fun i => l.tag p ∈ labels i
  have hCover : B.filter (fun i => ¬low i) ⊆ T.biUnion hit := by
    intro i hi
    obtain ⟨hiB, hBad⟩ := Finset.mem_filter.mp hi
    have hex : ∃ p ∈ high l (labels i), L < orderOf (z p) := by
      by_contra! hn
      exact hBad hn
    obtain ⟨p, hp, hgt⟩ := hex
    have hpT : p ∈ T := Finset.mem_filter.mpr ⟨high_mono l (hsub i hiB) hp, hgt⟩
    exact Finset.mem_biUnion.mpr
      ⟨p, hpT, Finset.mem_filter.mpr ⟨hiB, ((mem_high l).mp hp).2⟩⟩
  have hDegree (p : ℕ) (hp : p ∈ T) : (hit p).card ≤ D :=
    hdeg _ ((mem_high l).mp (Finset.mem_filter.mp hp).1).2
  have hLoss : (B.filter (fun i => ¬low i)).card ≤ m * D :=
    ((Finset.card_le_card hCover).trans
      (Finset.card_biUnion_le_card_mul T hit D hDegree)).trans (Nat.mul_le_mul_right D hLarge)
  rw [← Finset.card_filter_add_card_filter_not (s := B) low]
  exact Nat.add_le_add_left hLoss _

/-- A small product of local orders gives the deletion bound directly. -/
theorem card_low_of_product_lt (l : Labels M) (a : Finset β) (z : Word) (B : Finset ι)
    (labels : ι → Finset β) {L m D : ℕ} (hL : 0 < L)
    (hprod : (∏ p ∈ high l a, orderOf (z p)) < L ^ (m + 1))
    (hsub : ∀ i ∈ B, labels i ⊆ a)
    (hdeg : ∀ r ∈ a, (B.filter fun i => r ∈ labels i).card ≤ D) :
    B.card ≤ (B.filter fun i => ∀ p ∈ high l (labels i), orderOf (z p) ≤ L).card +
      m * D :=
  card_low l a z B labels hsub hdeg (card_large _ z hL hprod)

/-- Forcing an s-tuple of records with at most d prime labels apiece forces
at most sd prime labels in all. -/
theorem card_required (l : Labels M) (labels : ι → Finset β) {s d : ℕ}
    (v : Fin s → ι) (hlabels : ∀ j, (high l (labels (v j))).card ≤ d) :
    (high l (TestForcing.required labels v)).card ≤ s * d := by
  have he : high l (TestForcing.required labels v) =
      Finset.univ.biUnion (fun j => high l (labels (v j))) := by
    ext p
    simp only [mem_high, TestForcing.required, Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hS, j, hj⟩
      exact ⟨j, hS, hj⟩
    · rintro ⟨j, hS, hj⟩
      exact ⟨hS, j, hj⟩
  rw [he]
  simpa only [Finset.card_univ, Fintype.card_fin] using
    Finset.card_biUnion_le_card_mul Finset.univ (fun j => high l (labels (v j))) d
      (fun j _ => hlabels j)

end BPSW.WordCut

#check @BPSW.WordCut.card_large
#check @BPSW.WordCut.card_low
#check @BPSW.WordCut.card_low_of_product_lt
#check @BPSW.WordCut.card_required
#print axioms BPSW.WordCut.card_large
#print axioms BPSW.WordCut.card_low
#print axioms BPSW.WordCut.card_low_of_product_lt
#print axioms BPSW.WordCut.card_required
