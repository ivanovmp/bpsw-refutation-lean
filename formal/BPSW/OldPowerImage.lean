import BPSW.OldPower
import Mathlib.GroupTheory.Index

set_option Elab.async false

namespace BPSW.OldPowerImage

variable {U : Type*} [CommGroup U]

/-- The image of K under the e-th power homomorphism in U. -/
def powerImage (K : Subgroup U) (e : ℕ) : Subgroup U :=
  K.map (powMonoidHom e)

/-- An element is in the image precisely when it has a root in K. -/
theorem mem_powerImage_iff (K : Subgroup U) (e : ℕ) (x : U) :
    x ∈ powerImage K e ↔ ∃ z ∈ K, z ^ e = x :=
  Subgroup.mem_map

/-- The kernel of the quotient map by the power image consists of
elements admitting an e-th root in K. -/
theorem quotient_powerImage_eq_one_iff (K : Subgroup U) (e : ℕ) (x : U) :
    QuotientGroup.mk' (powerImage K e) x = 1 ↔ ∃ z ∈ K, z ^ e = x :=
  (QuotientGroup.eq_one_iff x).trans (mem_powerImage_iff K e x)

variable [Finite U]

/-- The index of the power image is the original index times the
number of e-torsion elements in K. -/
theorem index_powerImage (K : Subgroup U) (e : ℕ) :
    (powerImage K e).index = K.index * Nat.card {z : K // (z : U) ^ e = 1} := by
  let f : U →* U := powMonoidHom e
  have hCard : Nat.card {z : K // (z : U) ^ e = 1} * Nat.card (powerImage K e) =
      Nat.card K := by
    change Nat.card (f.ker.subgroupOf K) * Nat.card (K.map f) = Nat.card K
    rw [← Subgroup.relIndex_ker (K := K) f]
    exact (f.ker.subgroupOf K).card_mul_index
  apply Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := ↥(powerImage K e)))
  calc
    Nat.card (powerImage K e) * (powerImage K e).index = Nat.card U :=
      (powerImage K e).card_mul_index
    _ = Nat.card K * K.index := K.card_mul_index.symm
    _ = _ := by
      rw [← hCard]
      ac_rfl

/-- It suffices to count all e-torsion in the ambient group. -/
theorem index_powerImage_le (K : Subgroup U) (e : ℕ) :
    (powerImage K e).index ≤ K.index * Nat.card {z : U // z ^ e = 1} := by
  rw [index_powerImage]
  apply Nat.mul_le_mul_left
  exact Nat.card_le_card_of_injective
    (fun z : {z : K // (z : U) ^ e = 1} => (⟨z.val.val, z.property⟩ : {z : U // z ^ e = 1}))
    (by
      intro x y h
      have hVal : x.val.val = y.val.val :=
        congrArg (fun z : {z : U // z ^ e = 1} => z.val) h
      exact Subtype.ext (Subtype.ext hVal))

end BPSW.OldPowerImage

#check @BPSW.OldPowerImage.mem_powerImage_iff
#check @BPSW.OldPowerImage.quotient_powerImage_eq_one_iff
#check @BPSW.OldPowerImage.index_powerImage
#check @BPSW.OldPowerImage.index_powerImage_le
#print axioms BPSW.OldPowerImage.mem_powerImage_iff
#print axioms BPSW.OldPowerImage.quotient_powerImage_eq_one_iff
#print axioms BPSW.OldPowerImage.index_powerImage
#print axioms BPSW.OldPowerImage.index_powerImage_le
