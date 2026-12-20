import BPSW.OldPowerImage
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic

set_option Elab.async false

open scoped BigOperators Classical

namespace BPSW.LocalImage

variable {ι U : Type*} {G : ι → Type*} [CommGroup U] [∀ i, CommGroup (G i)]

private def coordinatePower (m : ι → ℕ) : (∀ i, G i) →* (∀ i, G i) where
  toFun x i := (x i) ^ m i
  map_one' := funext fun i => one_pow (m i)
  map_mul' x y := funext fun i => mul_pow (x i) (y i) (m i)

/-- The subgroup obtained by taking the prescribed powers in each
coordinate and transporting the result to U. -/
def localImage (ρ : (∀ i, G i) ≃* U) (m : ι → ℕ) : Subgroup U :=
  (coordinatePower m).range.map ρ.toMonoidHom

/-- Membership means having a simultaneous root in the coordinate groups. -/
theorem mem_localImage_iff (ρ : (∀ i, G i) ≃* U) (m : ι → ℕ) (z : U) :
    z ∈ localImage ρ m ↔ ∃ x : ∀ i, G i, ρ (fun i => (x i) ^ m i) = z := by
  constructor
  · rintro ⟨_, ⟨x, rfl⟩, h⟩
    exact ⟨x, h⟩
  · rintro ⟨x, hx⟩
    exact ⟨coordinatePower m x, ⟨x, rfl⟩, hx⟩

variable [Fintype ι] [∀ i, Finite (G i)]

/-- The index of the simultaneous power image is the product of the
numbers of roots of unity at the prescribed exponents. -/
theorem index_eq_prod_card_roots (ρ : (∀ i, G i) ≃* U) (m : ι → ℕ) :
    (localImage ρ m).index = ∏ i, Nat.card {x : G i // x ^ m i = 1} := by
  let f := coordinatePower (G := G) m
  let e : ↥f.ker ≃ (∀ i, {x : G i // x ^ m i = 1}) :=
    { toFun := fun x i => ⟨x.val i, congrFun (show f x.val = 1 from x.property) i⟩
      invFun := fun x => ⟨fun i => (x i).val, funext fun i => (x i).property⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => funext fun _ => Subtype.ext rfl }
  calc
    (localImage ρ m).index = f.range.index := Subgroup.index_map_equiv f.range ρ
    _ = Nat.card f.ker := Subgroup.index_range
    _ = Nat.card (∀ i, {x : G i // x ^ m i = 1}) := Nat.card_congr e
    _ = _ := Nat.card_pi

/-- In a cyclic coordinate of positive exponent m_i there are at most
m_i roots of unity, so the total index is bounded by the product. -/
theorem index_le [∀ i, IsCyclic (G i)] (ρ : (∀ i, G i) ≃* U) (m : ι → ℕ)
    (hm : ∀ i, 0 < m i) :
    (localImage ρ m).index ≤ ∏ i, m i := by
  rw [index_eq_prod_card_roots]
  apply Finset.prod_le_prod'
  intro i _
  letI : Fintype (G i) := Fintype.ofFinite _
  letI : Fintype {x : G i // x ^ m i = 1} := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  exact IsCyclic.card_pow_eq_one_le (hm i)

end BPSW.LocalImage

#check @BPSW.LocalImage.localImage
#check @BPSW.LocalImage.mem_localImage_iff
#check @BPSW.LocalImage.index_eq_prod_card_roots
#check @BPSW.LocalImage.index_le
#print axioms BPSW.LocalImage.mem_localImage_iff
#print axioms BPSW.LocalImage.index_eq_prod_card_roots
#print axioms BPSW.LocalImage.index_le
