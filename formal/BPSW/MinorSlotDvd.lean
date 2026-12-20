import BPSW.MinorArray
import BPSW.MinorTag
import Mathlib.Data.Nat.Squarefree
import Mathlib.RingTheory.Coprime.Lemmas

set_option Elab.async false
set_option exponentiation.threshold 12000
set_option maxHeartbeats 850000

open scoped BigOperators Classical
open BPSW.BandFamily BPSW.MinorArray

namespace BPSW.MinorSlotDvd

variable {J b m : ℕ} {I : Finset ℕ} {P : ℕ → Finset ℕ}

private def slot (X : Arr I P m) (z : Fin m × ↥I) : ℕ := (X z.1 z.2).val

private theorem total_eq_prod (X : Arr I P m) : total X = ∏ z, slot X z :=
  (Fintype.prod_prod_type (slot X)).symm

private theorem slot_pairwise (hf : Family J b I P) (hg : 1 ≤ BandGrid.g J b)
    (X : Arr I P m) (hu : MinorArray.Unique X) :
    Pairwise (fun a b => IsRelPrime (slot X a) (slot X b)) := by
  rintro ⟨j,i⟩ ⟨k,l⟩ hn
  apply Nat.coprime_iff_isRelPrime.mp
  apply (Nat.coprime_primes (MinorTag.is_prime hf (X j) i) (MinorTag.is_prime hf (X k) l)).mpr
  intro he
  have hil : i = l := by
    apply Subtype.ext
    by_contra hne
    exact Finset.disjoint_left.mp (BandFamily.disjoint hf hg i.property l.property hne)
      (X j i).property (he.symm ▸ (X k l).property)
  subst l
  exact hn (Prod.ext (hu i (Subtype.ext he)) rfl)

theorem squarefree (hf : Family J b I P) (hg : 1 ≤ BandGrid.g J b)
    (X : Arr I P m) (hu : MinorArray.Unique X) : Squarefree (total X) := by
  rw [total_eq_prod X]
  exact Finset.squarefree_prod_of_pairwise_isCoprime ((slot_pairwise hf hg X hu).set_pairwise _)
    (fun z _ => (MinorTag.is_prime hf (X z.1) z.2).squarefree)

theorem dvd_iff (hf : Family J b I P) (hg : 1 ≤ BandGrid.g J b)
    (X : Arr I P m) (hu : MinorArray.Unique X) (x : ℕ) :
    total X ∣ x ↔ ∀ (i : ↥I) (j : Fin m), (X j i).val ∣ x := by
  rw [total_eq_prod X]
  constructor
  · intro hd i j
    exact (Finset.dvd_prod_of_mem (slot X) (Finset.mem_univ (j,i))).trans hd
  · intro hd
    exact Fintype.prod_dvd_of_isRelPrime (slot_pairwise hf hg X hu) (fun z => hd z.2 z.1)

end BPSW.MinorSlotDvd

#check @BPSW.MinorSlotDvd.squarefree
#check @BPSW.MinorSlotDvd.dvd_iff
#print axioms BPSW.MinorSlotDvd.squarefree
#print axioms BPSW.MinorSlotDvd.dvd_iff
