import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Max

set_option Elab.async false
open scoped BigOperators Classical

namespace BPSW.MasterPivot

variable {G : Type*} [CommGroup G] {n d : ℕ}

/-- A word uses each generator with exponent below d. -/
noncomputable def word (χ : Fin n → G) (e : Fin n → Fin d) : G :=
  ∏ i, χ i ^ (e i).val

/-- Distinguish two different exponent vectors at their first different pivot. -/
theorem word_injective {K : Fin n → Type*} [∀ i, CommGroup (K i)]
    (χ : Fin n → G) (π : ∀ i, G →* K i)
    (hord : ∀ i, d ≤ orderOf (π i (χ i)))
    (htri : ∀ i j, i < j → π i (χ j) = 1) :
    Function.Injective (word (d := d) χ) := by
  intro e f heq
  by_contra hne
  let S := Finset.univ.filter fun i => e i ≠ f i
  have hs : S.Nonempty := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  let i := S.min' hs
  have hi : e i ≠ f i := (Finset.mem_filter.mp (S.min'_mem hs)).2
  have hother (j : Fin n) (hji : j ≠ i) :
      π i (χ j) ^ (e j).val = π i (χ j) ^ (f j).val := by
    rcases lt_or_gt_of_ne hji with hj | hj
    · have hsame : e j = f j := by
        by_contra hn
        exact (not_le_of_gt hj) (S.min'_le j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩))
      rw [hsame]
    · rw [htri i j hj, one_pow, one_pow]
  have h : (∏ j, π i (χ j) ^ (e j).val) = ∏ j, π i (χ j) ^ (f j).val := by
    simpa only [word, map_prod, map_pow] using congrArg (π i) heq
  have he : (∏ j ∈ Finset.univ.erase i, π i (χ j) ^ (e j).val) =
      ∏ j ∈ Finset.univ.erase i, π i (χ j) ^ (f j).val :=
    Finset.prod_congr rfl fun j hj => hother j (Finset.mem_erase.mp hj).1
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ (fun j => π i (χ j) ^ (f j).val) (Finset.mem_univ i),
    he] at h
  apply hi
  apply Fin.ext
  exact pow_injOn_Iio_orderOf (lt_of_lt_of_le (e i).isLt (hord i))
    (lt_of_lt_of_le (f i).isLt (hord i)) (mul_right_cancel h)

/-- Cancel the unwanted coordinates in a common fibre. Each discarded value
costs at most one copy of the possible differences in the retained group. -/
theorem card_of_pivot_differences {K : Fin n → Type*} [∀ i, CommGroup (K i)]
    (χ : Fin n → G) (π : ∀ i, G →* K i)
    (hord : ∀ i, d ≤ orderOf (π i (χ i)))
    (htri : ∀ i j, i < j → π i (χ j) = 1)
    {H : Type*} [Fintype H] (discard : (Fin n → Fin d) → H)
    (good : Finset G)
    (hgood : ∀ e f, discard e = discard f → word χ e / word χ f ∈ good) :
    d ^ n ≤ Fintype.card H * good.card := by
  let E := Fin n → Fin d
  let image : Set H := Set.range discard
  have hex (y : ↥image) : ∃ e : E, discard e = y.val := y.property
  let value (e : E) : ↥image := ⟨discard e, e, rfl⟩
  let rep (e : E) : E := Classical.choose (hex (value e))
  have heq (e f : E) (h : discard e = discard f) : rep e = rep f :=
    congrArg (fun y : ↥image => Classical.choose (hex y))
      (show value e = value f from Subtype.ext h)
  let code (e : E) : H × ↥good :=
    (discard e, ⟨word χ e / word χ (rep e), hgood _ _ (Classical.choose_spec (hex (value e))).symm⟩)
  have hinj : Function.Injective code := by
    intro e f hef
    have h₁ : discard e = discard f := congrArg Prod.fst hef
    have h₂ : word χ e / word χ (rep e) = word χ f / word χ (rep f) :=
      congrArg (fun x : H × ↥good => x.2.val) hef
    rw [heq e f h₁] at h₂
    exact word_injective χ π hord htri (div_left_inj.mp h₂)
  simpa only [E, Fintype.card_fun, Fintype.card_fin, Fintype.card_prod,
    Fintype.card_coe] using Fintype.card_le_of_injective code hinj

end BPSW.MasterPivot

#check @BPSW.MasterPivot.word_injective
#print axioms BPSW.MasterPivot.word_injective
#check @BPSW.MasterPivot.card_of_pivot_differences
#print axioms BPSW.MasterPivot.card_of_pivot_differences
