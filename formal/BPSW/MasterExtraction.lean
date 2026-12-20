import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Union
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

set_option Elab.async false
open scoped BigOperators Classical
namespace BPSW.MasterExtraction

variable {α β : Type*}

/-- Deleting all carriers of one pivot leaves enough choices.
Use the full label sets for the degree and the high-order sets for the pivot. -/
theorem exists_sparse_position (A : Finset α) (high full : α → Finset β)
    {B D : ℕ} (hB : 0 < B) (_hD : D ≤ B)
    (hsize : ∀ a ∈ A, (full a).card ≤ D)
    (hwide : B ≤ (A.biUnion high).card) :
    ∃ a ∈ A, ∃ p ∈ high a,
      (B - D) * A.card ≤ B * (A.filter fun b => p ∉ full b).card := by
  let U := A.biUnion high
  have hU : 0 < U.card := hB.trans_le hwide
  let R (p : β) := A.filter fun b => p ∉ full b
  have hdeg : (U.card - D) * A.card ≤ ∑ p ∈ U, (R p).card := by
    calc
      _ = ∑ _b ∈ A, (U.card - D) := by
        rw [Finset.sum_const, nsmul_eq_mul, Nat.cast_id, Nat.mul_comm]
      _ ≤ ∑ b ∈ A, ∑ p ∈ U, if p ∉ full b then 1 else (0 : ℕ) := by
        refine Finset.sum_le_sum fun b hb => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Nat.cast_id, Nat.mul_one]
        have heq : U.filter (fun p => p ∉ full b) = U \ full b := by
          ext p
          simp
        rw [heq]
        exact (Nat.sub_le_sub_left (hsize b hb) U.card).trans (Finset.le_card_sdiff _ _)
      _ = _ := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro p _
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Nat.cast_id, Nat.mul_one]
  have hsum : ∑ _p ∈ U, (B - D) * A.card ≤ ∑ p ∈ U, B * (R p).card := by
    rw [Finset.sum_const, nsmul_eq_mul, Nat.cast_id, ← Finset.mul_sum]
    refine le_trans ?_ (Nat.mul_le_mul_left B hdeg)
    rw [← Nat.mul_assoc, ← Nat.mul_assoc]
    apply Nat.mul_le_mul_right
    have hu : B ≤ U.card := hwide
    have h₁ := Nat.mul_le_mul_right D hu
    rw [Nat.mul_sub, Nat.mul_sub, Nat.mul_comm U.card B]
    exact Nat.sub_le_sub_left h₁ _
  by_contra hnone
  have hlt : ∑ p ∈ U, B * (R p).card < ∑ _p ∈ U, (B - D) * A.card := by
    apply Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp hU)
    intro p hp
    obtain ⟨a, ha, hp'⟩ := Finset.mem_biUnion.mp hp
    exact lt_of_not_ge fun h => hnone ⟨a, ha, p, hp', h⟩
  exact (not_lt_of_ge hsum) hlt

/-- A finite form of the triangular extraction. The width condition is needed
only on surviving subfamilies with at least m distinct witnesses. -/
theorem exists_triangular (high full : α → Finset β) {B D m : ℕ}
    (hB : 0 < B) (hD : D ≤ B) (A : Finset α)
    (hsize : ∀ a ∈ A, (full a).card ≤ D)
    (hwide : ∀ U ⊆ A, m ≤ U.card → B ≤ (U.biUnion high).card)
    (r : ℕ) (hcount : B ^ r * m ≤ (B - D) ^ r * A.card) :
    ∃ a : Fin r → α, ∃ p : Fin r → β,
      (∀ i, a i ∈ A) ∧ (∀ i, p i ∈ high (a i)) ∧
      ∀ i j, i < j → p i ∉ full (a j) := by
  induction r generalizing A with
  | zero =>
    exact ⟨Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | succ r ih =>
    have hm : m ≤ A.card := by
      apply Nat.le_of_mul_le_mul_left _ (show 0 < B ^ (r + 1) from Nat.pow_pos hB)
      exact hcount.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.sub_le _ _) _))
    obtain ⟨b, hb, q, hq, hret⟩ := exists_sparse_position A high full hB hD hsize
      (hwide A (Finset.Subset.refl _) hm)
    let T := A.filter fun a => q ∉ full a
    have hsub : T ⊆ A := Finset.filter_subset _ _
    have hcnt : B ^ r * m ≤ (B - D) ^ r * T.card := by
      apply Nat.le_of_mul_le_mul_left _ hB
      calc
        _ = B ^ (r + 1) * m := by rw [pow_succ', Nat.mul_assoc]
        _ ≤ (B - D) ^ (r + 1) * A.card := hcount
        _ = (B - D) ^ r * ((B - D) * A.card) := by rw [pow_succ, Nat.mul_assoc]
        _ ≤ (B - D) ^ r * (B * T.card) := Nat.mul_le_mul_left _ hret
        _ = _ := Nat.mul_left_comm _ _ _
    obtain ⟨a, p, ha, hp, hn⟩ := ih T (fun x hx => hsize x (hsub hx))
      (fun U hU => hwide U (hU.trans hsub)) hcnt
    refine ⟨Fin.cons b a, Fin.cons q p, ?_, ?_, ?_⟩
    · exact Fin.cases hb (fun i => hsub (ha i))
    · exact Fin.cases hq hp
    · intro i j
      refine Fin.cases ?_ (fun j => ?_) j
      · intro hi
        exact False.elim (not_lt_of_ge (Fin.zero_le i) hi)
      · refine Fin.cases ?_ (fun i => ?_) i
        · intro _
          simpa using (Finset.mem_filter.mp (ha j)).2
        · intro hij
          simpa using hn i j (Fin.succ_lt_succ_iff.mp hij)

/-- Distinct high supports of bounded size force the width needed above. -/
theorem wide_of_distinct (high : α → Finset β) (A : Finset α) {B D m : ℕ}
    (hinj : Set.InjOn high ↑A)
    (hsmall : ∀ a ∈ A, (high a).card ≤ D)
    (hbin : (∑ j ∈ Finset.range (D + 1), B.choose j) < m) :
    ∀ U ⊆ A, m ≤ U.card → B ≤ (U.biUnion high).card := by
  intro U hU hm
  by_contra hb
  let V := U.biUnion high
  have hv : V.card ≤ B := (lt_of_not_ge hb).le
  have hcard : U.card ≤ ∑ j ∈ Finset.range (D + 1), B.choose j := by
    calc
      _ = (U.image high).card := (Finset.card_image_of_injOn (hinj.mono hU)).symm
      _ ≤ ((Finset.range (D + 1)).biUnion fun j => V.powersetCard j).card := by
        apply Finset.card_le_card
        intro s hs
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hs
        refine Finset.mem_biUnion.mpr ⟨(high a).card,
          Finset.mem_range.mpr (Nat.lt_succ_of_le (hsmall a (hU ha))), ?_⟩
        exact Finset.mem_powersetCard.mpr
          ⟨fun p hp => Finset.mem_biUnion.mpr ⟨a, ha, hp⟩, rfl⟩
      _ ≤ ∑ j ∈ Finset.range (D + 1), (V.powersetCard j).card := Finset.card_biUnion_le
      _ ≤ _ := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [Finset.card_powersetCard]
        exact Nat.choose_le_choose j hv
  exact (not_lt_of_ge (hm.trans hcard)) hbin

end BPSW.MasterExtraction
#check @BPSW.MasterExtraction.exists_sparse_position
#check @BPSW.MasterExtraction.exists_triangular
#print axioms BPSW.MasterExtraction.exists_sparse_position
#print axioms BPSW.MasterExtraction.exists_triangular
#check @BPSW.MasterExtraction.wide_of_distinct
#print axioms BPSW.MasterExtraction.wide_of_distinct
