import BPSW.MinorArray
import BPSW.MinorTag

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000

open scoped BigOperators Classical
open BPSW.BandFamily BPSW.TagChoice BPSW.MinorArray

namespace BPSW.MinorUnique

variable {I : Finset ℕ} {P : ℕ → Finset ℕ} {m : ℕ}

private def slots (A : Arr I P m) (i : ↥I) : Finset ↥(P i.val) :=
  Finset.univ.image (fun j => A j i)

private theorem card_slots (A : Arr I P m) (hA : Unique A) (i : ↥I) :
    (slots A i).card = m := by
  rw [slots, Finset.card_image_of_injective _ (hA i), Finset.card_univ, Fintype.card_fin]

private theorem total_eq_prod_slots (A : Arr I P m) (hA : Unique A) :
    total A = ∏ i : ↥I, ∏ p ∈ slots A i, p.val := by
  unfold total TagChoice.product
  rw [Finset.prod_comm]
  exact Finset.prod_congr rfl fun i _ =>
    (Finset.prod_image (f := Subtype.val) (hA i).injOn).symm

private theorem slot_dvd (A : Arr I P m) (i : ↥I) (j : Fin m) : (A j i).val ∣ total A :=
  (Finset.dvd_prod_of_mem (fun k : ↥I => (A j k).val) (Finset.mem_univ i)).trans
    (Finset.dvd_prod_of_mem (fun k => product (A k)) (Finset.mem_univ j))

theorem eq_of_dvd {J b W u : ℕ} (h : Family J b I P) (hg : 1 ≤ BandGrid.g J b)
    (hW : ∀ i ∈ I, ∀ p ∈ P i, p ≤ W) (A A' : Arr I P m) (hA : Unique A) (hA' : Unique A')
    (hd : total A' ∣ total A * u) (hu : ∀ p : ℕ, p.Prime → p ≤ W → ¬ p ∣ u) :
    total A' = total A ∧ ∀ i, Set.range (fun j => A' j i) = Set.range (fun j => A j i) := by
  have he (i : ↥I) : slots A' i = slots A i := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro p hp
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hp
      have hprime := MinorTag.is_prime h (A' j) i
      have hle := hW i i.property _ (A' j i).property
      have hpA := (hprime.dvd_mul.mp ((slot_dvd A' i j).trans hd)).resolve_right
        (hu _ hprime hle)
      obtain ⟨k, _, hk⟩ := (hprime.prime.dvd_finsetProd_iff (fun k => product (A k))).mp hpA
      obtain ⟨r, hr⟩ := (MinorTag.product_dvd_iff h (A k) _ hprime).mp hk
      have hir : i = r := by
        apply Subtype.ext
        by_contra hne
        exact Finset.disjoint_left.mp (BandFamily.disjoint h hg i.property r.property hne)
          (A' j i).property (hr.symm ▸ (A k r).property)
      subst r
      exact Finset.mem_image.mpr ⟨k, Finset.mem_univ _, Subtype.ext hr.symm⟩
    · rw [card_slots A hA, card_slots A' hA']
  refine ⟨?_, ?_⟩
  · rw [total_eq_prod_slots A hA, total_eq_prod_slots A' hA']
    exact Finset.prod_congr rfl fun i _ => by rw [he i]
  · intro i
    ext x
    have hx : x ∈ slots A' i ↔ x ∈ slots A i := by rw [he i]
    simpa only [slots, Finset.mem_image, Finset.mem_univ, true_and, Set.mem_range] using hx

end BPSW.MinorUnique

#check @BPSW.MinorUnique.eq_of_dvd
#print axioms BPSW.MinorUnique.eq_of_dvd
