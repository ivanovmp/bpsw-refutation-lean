import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Pi

set_option Elab.async false
set_option maxHeartbeats 650000
open scoped BigOperators Classical

namespace BPSW.CutoffTensor

theorem transfer {I α β : Type} [Fintype I] [Fintype α] [Fintype β] {D : ℕ}
    (K : α → β → ℝ) (hK : ∀ a b, 0 ≤ K a b)
    (t : I → Fin D → α) (hi : Function.Injective t)
    (T : Finset (Fin D → β)) (hT : ∀ x y, (∀ i, K (t x i) (y i) ≠ 0) → y ∈ T)
    {C : ℝ} (hc : ∀ b, (∑ a, K a b) ≤ C) :
    (∑ x, ∏ i, ∑ b, K (t x i) b) ≤ T.card * C^D := by
  let f (z : Fin D → α) (y : Fin D → β) := ∏ i, K (z i) (y i)
  have he (x : I) : (∏ i, ∑ b, K (t x i) b) = ∑ y ∈ T, f (t x) y := by
    refine (Fintype.prod_sum (κ := fun _ : Fin D => β) fun i b => K (t x i) b).trans ?_
    symm
    refine Finset.sum_subset (Finset.subset_univ _) ?_
    intro y _ hy
    by_contra hn
    exact hy (hT x y (fun i => Finset.prod_ne_zero_iff.mp hn i (Finset.mem_univ _)))
  calc
    _ = ∑ y ∈ T, ∑ x, f (t x) y := by simp_rw [he]; rw [Finset.sum_comm]
    _ ≤ ∑ _y ∈ T, C^D := by
      refine Finset.sum_le_sum fun y _ => ?_
      calc
        _ = ∑ z ∈ Finset.univ.image t, f z y :=
          (Finset.sum_image (f := fun z => f z y) hi.injOn).symm
        _ ≤ ∑ z : Fin D → α, f z y :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            fun z _ _ => Finset.prod_nonneg fun i _ => hK _ _
        _ = ∏ i, ∑ a, K a (y i) :=
          (Fintype.prod_sum (κ := fun _ : Fin D => α) fun i a => K a (y i)).symm
        _ ≤ ∏ _i : Fin D, C :=
          Finset.prod_le_prod (fun _ _ => Finset.sum_nonneg fun _ _ => hK _ _) (fun _ _ => hc _)
        _ = _ := by rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    _ = _ := by rw [Finset.sum_const,nsmul_eq_mul]

end BPSW.CutoffTensor

#check @BPSW.CutoffTensor.transfer
#print axioms BPSW.CutoffTensor.transfer
