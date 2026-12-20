import BPSW.MinorVisitedPrimes
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

set_option Elab.async false

open scoped BigOperators Classical

namespace BPSW.MinorInitialSupport

open MinorArray (Arr Unique total)
open MinorPlace (Place)
open BandFamily (Family)

variable {I : Finset ℕ} {P : ℕ → Finset ℕ} {m J b : ℕ}

def slot (X : Arr I P m) (z : Fin m × ↥I) : ℕ := (X z.1 z.2).val

def slots (X : Arr I P m) : Finset ℕ := Finset.univ.image (slot X)

theorem support_singleton (x : Place I P m) :
    MinorVisitedPrimes.support {x} = slots x.1 := by
  exact Finset.singleton_biUnion

theorem slot_injective (hf : Family J b I P) (hg : 1 ≤ BandGrid.g J b)
    (X : Arr I P m) (hu : Unique X) : Function.Injective (slot X) := by
  rintro ⟨j, i⟩ ⟨k, l⟩ he
  change (X j i).val = (X k l).val at he
  have hil : i = l := by
    apply Subtype.ext
    by_contra hne
    exact Finset.disjoint_left.mp (BandFamily.disjoint hf hg i.property l.property hne)
      (X j i).property (he.symm ▸ (X k l).property)
  subst l
  exact Prod.ext (hu i (Subtype.ext he)) rfl

theorem card (hf : Family J b I P) (hg : 1 ≤ BandGrid.g J b)
    (X : Arr I P m) (hu : Unique X) : (slots X).card = m*I.card := by
  rw [slots, Finset.card_image_of_injective _ (slot_injective hf hg X hu),
    Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_coe]

theorem prod (hf : Family J b I P) (hg : 1 ≤ BandGrid.g J b)
    (X : Arr I P m) (hu : Unique X) : (∏ p ∈ slots X, p) = total X := by
  rw [slots, Finset.prod_image (slot_injective hf hg X hu).injOn]
  exact Fintype.prod_prod_type (slot X)

theorem weight (hf : Family J b I P) (hg : 1 ≤ BandGrid.g J b)
    (X : Arr I P m) (hu : Unique X) :
    (∏ p ∈ slots X, 1/((p:ℝ)+1)) ≤ 1/(total X:ℝ) := by
  calc
    _ ≤ ∏ p ∈ slots X, 1/(p:ℝ) := by
      refine Finset.prod_le_prod (fun p _ => div_nonneg zero_le_one (by positivity)) ?_
      intro p hp
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hp
      have hk : Nat.Prime (slot X k) := MinorTag.is_prime hf (X k.1) k.2
      exact one_div_le_one_div_of_le (by exact_mod_cast hk.pos)
        (le_add_of_nonneg_right zero_le_one)
    _ = _ := by
      rw [Finset.prod_div_distrib, Finset.prod_const_one, ← Nat.cast_prod, prod hf hg X hu]

end BPSW.MinorInitialSupport

#check @BPSW.MinorInitialSupport.support_singleton
#check @BPSW.MinorInitialSupport.slot_injective
#check @BPSW.MinorInitialSupport.card
#check @BPSW.MinorInitialSupport.prod
#check @BPSW.MinorInitialSupport.weight
#print axioms BPSW.MinorInitialSupport.support_singleton
#print axioms BPSW.MinorInitialSupport.slot_injective
#print axioms BPSW.MinorInitialSupport.card
#print axioms BPSW.MinorInitialSupport.prod
#print axioms BPSW.MinorInitialSupport.weight
