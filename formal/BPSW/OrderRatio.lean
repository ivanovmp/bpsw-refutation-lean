import BPSW.OrderVector

set_option Elab.async false
open scoped BigOperators Classical

namespace BPSW.OrderRatio

variable {ι : Type*} {G : ι → Type*} [∀ i, CommGroup (G i)] [∀ i, Fintype (G i)]

/-- Products of local orders are submultiplicative under division. -/
theorem ratio_le (I : Finset ι) (x y : ∀ i, G i) :
    (∏ i ∈ I, orderOf (x i / y i)) ≤
      (∏ i ∈ I, orderOf (x i)) * ∏ i ∈ I, orderOf (y i) := by
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_le_prod'
  intro i _
  rw [div_eq_mul_inv, ← orderOf_inv (y i)]
  exact Nat.le_of_dvd (mul_pos (orderOf_pos _) (orderOf_pos _))
    (Commute.all _ _).orderOf_mul_dvd_mul_orderOf

variable [∀ i, IsCyclic (G i)]

/-- Words padded by identities off I are counted at the cost of I only. -/
theorem sparse (I : Finset ι) (S : Finset (∀ i, G i))
    (off : ∀ z ∈ S, ∀ i ∉ I, z i = 1) {L : ℝ} (hL : 0 ≤ L)
    (h : ∀ z ∈ S, (↑(∏ i ∈ I, orderOf (z i)) : ℝ) ≤ L) :
    (S.card : ℝ) ≤ L ^ 3 * 2 ^ I.card := by
  let f (z : ∀ i, G i) : ∀ i : I, G i.val := fun i => z i.val
  have inj : Set.InjOn f ↑S := by
    intro x hx y hy he
    funext i
    by_cases hi : i ∈ I
    · exact congrFun he ⟨i,hi⟩
    · rw [off x hx i hi, off y hy i hi]
  have hb : ∀ z ∈ S.image f, (↑(∏ i, orderOf (z i)) : ℝ) ≤ L := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
    have hh := h x hx
    rw [← Finset.prod_coe_sort I (fun i => orderOf (x i))] at hh
    exact hh
  have hh := OrderVector.count _ hL hb
  rwa [Finset.card_image_of_injOn inj, Fintype.card_coe] at hh

theorem records (I : Finset ι) (S : Finset (∀ i, G i))
    (off : ∀ z ∈ S, ∀ i ∉ I, z i = 1) (L : ℕ)
    (h : ∀ z ∈ S, ∀ i ∈ I, orderOf (z i) ≤ L) :
    S.card ≤ (L ^ 2) ^ I.card := by
  let f (z : ∀ i, G i) : ∀ i : I, G i.val := fun i => z i.val
  have inj : Set.InjOn f ↑S := by
    intro x hx y hy he
    funext i
    by_cases hi : i ∈ I
    · exact congrFun he ⟨i,hi⟩
    · rw [off x hx i hi, off y hy i hi]
  have hb : ∀ z ∈ S.image f, ∀ i, orderOf (z i) ≤ L := by
    intro z hz i
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
    exact h x hx _ i.property
  have hh := OrderVector.records _ L hb
  rwa [Finset.card_image_of_injOn inj, Fintype.card_coe] at hh

end BPSW.OrderRatio

#check @BPSW.OrderRatio.ratio_le
#check @BPSW.OrderRatio.sparse
#check @BPSW.OrderRatio.records
#print axioms BPSW.OrderRatio.ratio_le
#print axioms BPSW.OrderRatio.sparse
#print axioms BPSW.OrderRatio.records
