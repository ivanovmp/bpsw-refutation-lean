import BPSW.LocalImage
import BPSW.OldProjection

set_option Elab.async false

open scoped BigOperators Classical

namespace BPSW.OldLateCard

open OldPowerImage OldProjection LocalImage

variable {ι U : Type*} {G : ι → Type*} [CommGroup U] [∀ i, CommGroup (G i)]

/-- A common power in every coordinate gives exactly the global power image. -/
theorem localImage_eq_powerImage_top (ρ : (∀ i, G i) ≃* U) (E : ℕ) :
    localImage ρ (fun _ => E) = powerImage (⊤ : Subgroup U) E := by
  ext z
  rw [mem_localImage_iff, mem_powerImage_iff]
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨ρ x, Subgroup.mem_top _, (map_pow ρ x E).symm.trans hx⟩
  · rintro ⟨y, _, hy⟩
    obtain ⟨x, rfl⟩ := ρ.surjective y
    exact ⟨x, (map_pow ρ x E).trans hy⟩

private theorem index_powerImage_top_eq_card_torsion [Finite U] (E : ℕ) :
    (powerImage (⊤ : Subgroup U) E).index = Nat.card {z : U // z ^ E = 1} := by
  let e : {z : ↥(⊤ : Subgroup U) // (z : U) ^ E = 1} ≃ {z : U // z ^ E = 1} :=
    { toFun := fun z => ⟨z.val.val, z.property⟩
      invFun := fun z => ⟨⟨z.val, Subgroup.mem_top _⟩, z.property⟩
      left_inv := fun _ => Subtype.ext (Subtype.ext rfl)
      right_inv := fun _ => Subtype.ext rfl }
  rw [index_powerImage, Subgroup.index_top, one_mul, Nat.card_congr e]

variable [Fintype ι] [∀ i, Finite (G i)]

/-- The order of the late quotient is exactly the product of the
numbers of E-torsion elements in the coordinate groups. -/
theorem card_lateGroup_eq_prod_roots [Fintype U] (ρ : (∀ i, G i) ≃* U) (E : ℕ) :
    Fintype.card (lateGroup U E) = ∏ i, Nat.card {z : G i // z ^ E = 1} := by
  rw [← Nat.card_eq_fintype_card]
  change Nat.card (U ⧸ powerImage (⊤ : Subgroup U) E) = _
  rw [← Subgroup.index_eq_card, ← localImage_eq_powerImage_top ρ E]
  exact index_eq_prod_card_roots ρ (fun _ => E)

/-- The E-torsion of the original group has the same coordinate formula. -/
theorem card_torsion_eq_prod_roots [Finite U] (ρ : (∀ i, G i) ≃* U) (E : ℕ) :
    Nat.card {z : U // z ^ E = 1} = ∏ i, Nat.card {z : G i // z ^ E = 1} := by
  rw [← index_powerImage_top_eq_card_torsion, ← localImage_eq_powerImage_top ρ E]
  exact index_eq_prod_card_roots ρ (fun _ => E)

/-- In the cyclic case the late quotient costs at most one factor E
for each coordinate. -/
theorem card_lateGroup_le [Fintype U] [∀ i, IsCyclic (G i)]
    (ρ : (∀ i, G i) ≃* U) {E : ℕ} (hE : 0 < E) :
    Fintype.card (lateGroup U E) ≤ E ^ Fintype.card ι := by
  rw [← Nat.card_eq_fintype_card]
  change Nat.card (U ⧸ powerImage (⊤ : Subgroup U) E) ≤ _
  rw [← Subgroup.index_eq_card, ← localImage_eq_powerImage_top ρ E]
  simpa only [Finset.prod_const, Finset.card_univ] using index_le ρ (fun _ => E) (fun _ => hE)

end BPSW.OldLateCard

#check @BPSW.OldLateCard.localImage_eq_powerImage_top
#check @BPSW.OldLateCard.card_lateGroup_eq_prod_roots
#check @BPSW.OldLateCard.card_torsion_eq_prod_roots
#check @BPSW.OldLateCard.card_lateGroup_le
#print axioms BPSW.OldLateCard.localImage_eq_powerImage_top
#print axioms BPSW.OldLateCard.card_lateGroup_eq_prod_roots
#print axioms BPSW.OldLateCard.card_torsion_eq_prod_roots
#print axioms BPSW.OldLateCard.card_lateGroup_le
