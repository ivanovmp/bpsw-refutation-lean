import BPSW.LocalVector
import BPSW.PrimitiveCrt

set_option Elab.async false

open scoped BigOperators Classical
open BPSW.MasterCrt BPSW.PrimitiveCrt

namespace BPSW.WordCount

private theorem cyclic_at {I : Finset ℕ} (hI : Primes I) (i : I) :
    IsCyclic (AddChar (Additive (ZMod i.val)ˣ) ℂ) := by
  letI : Fact i.val.Prime := ⟨hI _ i.property⟩
  exact LocalVector.cyclic ((ZMod i.val)ˣ)

private theorem restriction_injOn (I : Finset ℕ) (S : Finset Word)
    (off : ∀ z ∈ S, ∀ i ∉ I, z i = 1) :
    Set.InjOn (fun (z : Word) (i : I) => z i.val) (↑S : Set Word) := by
  intro x hx y hy he
  funext i
  by_cases hi : i ∈ I
  · exact congrFun he ⟨i, hi⟩
  · rw [off x hx i hi, off y hy i hi]

/-- Count words with bounded product of local orders when they are trivial
outside the indicated finite prime set. -/
theorem sparse (I : Finset ℕ) (hI : Primes I) (S : Finset Word)
    (off : ∀ z ∈ S, ∀ i ∉ I, z i = 1) {L : ℝ} (hL : 0 ≤ L)
    (h : ∀ z ∈ S, (↑(∏ i ∈ I, orderOf (z i)) : ℝ) ≤ L) :
    (S.card : ℝ) ≤ L ^ 3 * 2 ^ I.card := by
  letI : ∀ i : I, NeZero i.val := fun i => ⟨(hI _ i.property).ne_zero⟩
  letI : ∀ i : I, IsCyclic (AddChar (Additive (ZMod i.val)ˣ) ℂ) := cyclic_at hI
  let f (z : Word) (i : I) := z i.val
  have hb : ∀ z ∈ S.image f, (↑(∏ i, orderOf (z i)) : ℝ) ≤ L := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
    have hh := h x hx
    rw [← Finset.prod_coe_sort I (fun i => orderOf (x i))] at hh
    exact hh
  have hh := OrderVector.count _ hL hb
  rwa [Finset.card_image_of_injOn (restriction_injOn I S off), Fintype.card_coe] at hh

/-- Count records with a bound on each local order on the prime set. -/
theorem records (I : Finset ℕ) (hI : Primes I) (S : Finset Word)
    (off : ∀ z ∈ S, ∀ i ∉ I, z i = 1) (L : ℕ)
    (h : ∀ z ∈ S, ∀ i ∈ I, orderOf (z i) ≤ L) :
    S.card ≤ (L ^ 2) ^ I.card := by
  letI : ∀ i : I, NeZero i.val := fun i => ⟨(hI _ i.property).ne_zero⟩
  letI : ∀ i : I, IsCyclic (AddChar (Additive (ZMod i.val)ˣ) ℂ) := cyclic_at hI
  let f (z : Word) (i : I) := z i.val
  have hb : ∀ z ∈ S.image f, ∀ i, orderOf (z i) ≤ L := by
    intro z hz i
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
    exact h x hx _ i.property
  have hh := OrderVector.records _ L hb
  rwa [Finset.card_image_of_injOn (restriction_injOn I S off), Fintype.card_coe] at hh

end BPSW.WordCount

#check @BPSW.WordCount.sparse
#check @BPSW.WordCount.records
#print axioms BPSW.WordCount.sparse
#print axioms BPSW.WordCount.records
